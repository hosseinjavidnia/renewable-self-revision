import RenewableSelfRevision.Transport.Stocks

/-! Source path test and its finite system of difference inequalities. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport.Routes
open Markov Markov.Law Reserve Filter
open scoped Classical
variable {S A V : Type*} [Fintype A] {Q : Law S A} (R : Routes Q V)

def Cut : Prop := ∀ i v x, R.FromSource i v x → ∀ a, 0 < Q.p i a →
  ∀ n : ℕ, ((R.use i a v).take n).sum ≤ x

def Potential (m : S → V → ℝ) : Prop :=
  (∀ i a, 0 < Q.p i a → ∀ v, R.prev i a v = none → m (Q.dest i a) v ≤ R.load i a v) ∧
  (∀ i a, 0 < Q.p i a → ∀ u v, R.prev i a v = some u → R.replaced i u →
    m (Q.dest i a) v ≤ m i u - (R.use i a u).sum) ∧
  (∀ i v, R.replaced i v → ∀ a, 0 < Q.p i a → ∀ n : ℕ,
    ((R.use i a v).take n).sum ≤ m i v)

def minimum (i : S) (v : V) := sInf {x | R.FromSource i v x}

theorem source_lower (h : R.Cut) (i : S) (v : V) :
    BddBelow {x | R.FromSource i v x} := by
  obtain ⟨a,ha⟩ := (Perron.Block.ofLaw Q).live i
  exact ⟨0,fun _ hx => by simpa using h i v _ hx a ha 0⟩

theorem min_le (h : R.Cut) {i : S} {v : V} {x : ℝ} (hx : R.FromSource i v x) :
    R.minimum i v ≤ x := csInf_le (R.source_lower h i v) hx

theorem min_potential (h : R.Cut) : R.Potential R.minimum := by
  refine ⟨fun i a hp v hv => R.min_le h (.birth _ _ _ hp hv),?_,?_⟩
  · intro i a hp u v hv hu
    apply le_sub_iff_add_le.mpr
    apply le_csInf (show Set.Nonempty {x | R.FromSource i u x} from hu)
    intro x hx
    exact le_sub_iff_add_le.mp (R.min_le h (.carry _ _ _ _ _ hp hv hx))
  · intro i v hv a hp n
    exact le_csInf (show Set.Nonempty {x | R.FromSource i v x} from hv)
      (fun x hx => h i v x hx a hp n)

theorem potential_le {m : S → V → ℝ} (h : R.Potential m)
    {i : S} {v : V} {x : ℝ} (hx : R.FromSource i v x) : m i v ≤ x := by
  induction hx with
  | birth i a v hp hv => exact h.1 i a hp v hv
  | carry i a u v x hp hv hx ih =>
    exact (h.2.1 i a hp u v hv ⟨x,hx⟩).trans (sub_le_sub_right ih _)

theorem cut_iff : R.Cut ↔ ∃ m, R.Potential m := by
  refine ⟨fun h => ⟨_,R.min_potential h⟩,?_⟩
  rintro ⟨m,h⟩ i v x hx a hp n
  exact (h.2.2 i v ⟨x,hx⟩ a hp n).trans (R.potential_le h hx)

def Ready (B : ℝ) (i : S) (x : V → ℝ) : Prop :=
  ∀ v, R.replaced i v → R.minimum i v ≤ x v ∧ x v ≤ B

def Sufficient (B : ℝ) : Prop := ∃ K : ℝ,
  (∀ i v, R.minimum i v + K ≤ B) ∧ 0 ≤ K ∧
  ∀ i v a n, |((R.use i a v).take n).sum| ≤ K

theorem sufficient_eventually [Fintype S] [Fintype V] : ∀ᶠ B in atTop, R.Sufficient B := by
  obtain ⟨M,_,hM⟩ := finite_bound (fun iv : S × V => R.minimum iv.1 iv.2)
  obtain ⟨K,hK,hl⟩ := Perron.finite_lists (fun v i a => R.use i a v)
  filter_upwards [eventually_ge_atTop (M+K)] with B hb
  exact ⟨K,fun i v => (add_le_add_right ((le_abs_self _).trans (hM (i,v))) _).trans hb,
    hK.le,fun i v => hl v i⟩

theorem ready_full {B : ℝ} (hb : R.Sufficient B) (i : S) :
    R.Ready B i (fun _ => B) := by
  obtain ⟨K,hb,hK,_⟩ := hb
  exact fun v _ => ⟨(le_add_of_nonneg_right hK).trans (hb i v),le_rfl⟩

theorem replaced_funded (h : R.Cut) {B : ℝ} (hb : R.Sufficient B)
    {i : S} {x : V → ℝ} (hx : R.Ready B i x) {a : A} (hp : 0 < Q.p i a)
    {v : V} (hv : R.replaced i v) : funded B (x v) (R.use i a v) := by
  obtain ⟨K,hb,_,hK⟩ := hb
  exact funded_of_guard (hx v hv).2 (hx v hv).1 (hb i v) _ (hK i v a)
    ((R.min_potential h).2.2 i v hv a hp)

theorem ready_step [Fintype V] (h : R.Cut) {B : ℝ} (hb : R.Sufficient B)
    {i : S} {x : V → ℝ} (hx : R.Ready B i x) {a : A} (hp : 0 < Q.p i a) :
    R.Ready B (Q.dest i a) (R.advance B i x a) := by
  intro v hv
  have hm := R.min_potential h
  obtain ⟨K,hb,hK,hl⟩ := hb
  unfold advance
  cases he : R.prev i a v with
  | none => exact ⟨le_min ((le_add_of_nonneg_right hK).trans (hb _ _)) (hm.1 i a hp v he),
      min_le_left _ _⟩
  | some u =>
    have hu := R.replaced_prev hp he hv
    exact ⟨(hm.2.1 i a hp u v he hu).trans
      (suffix_lower (hx u hu).2 (hx u hu).1 (hb i u) _ (hl i u a)),remaining_cap (hx u hu).2 _⟩

end RenewableSelfRevision.Transport.Routes
