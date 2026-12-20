import RenewableSelfRevision.Chamber.Entrance
import RenewableSelfRevision.Hardware.Lane

open Set Real MeasureTheory Matrix Filter
open scoped ENNReal Classical
noncomputable section
namespace RenewableSelfRevision.Hardware.Restart

/-- After removal of external replacement edges, mass can be lost.
ν is the marked waiting-time submeasure for jump a from x, above
the deterministic delay d. It need not use the same law at all x. -/
structure Graph (S A : Type) [Fintype A] where
  live : Set S
  next : S → A → S
  ν : S → A → Measure ℝ
  d : S → A → ℝ
  nonneg : ∀ x a, 0 ≤ d x a
  random : S → A → Bool
  total : ∀ x, ∑ a, ν x a univ ≤ 1
  atom : ∀ x a, random x a = false → ∀ᵐ u ∂ν x a, u = 0
  clock : ∀ x a, random x a = true → ∀ᵐ u ∂ν x a, 0 < u
  early : ∀ x a, random x a = true → 0 < ν x a univ →
    ∀ δ : ℝ, 0 < δ → 0 < ν x a (Ioo 0 δ)

namespace Graph
variable {S A : Type} [Fintype A] (G : Graph S A)

def hit : ℕ → S → ℝ → ℝ≥0∞
  | 0, x, t => if x ∈ G.live ∧ 0 ≤ t then 1 else 0
  | n+1, x, t =>
    if x ∈ G.live then (if 0 ≤ t then 1 else 0)
    else ∑ a, ∫⁻ u, hit n (G.next x a) (t-G.d x a-u) ∂G.ν x a

theorem bounded (n : ℕ) (x : S) (t : ℝ) : G.hit n x t ≤ 1 := by
  induction n generalizing x t with
  | zero => rw [hit];split <;> simp
  | succ n ih =>
    rw [hit]
    split
    · split <;> simp
    refine le_trans (Finset.sum_le_sum ?_) (G.total x)
    intro a _
    simpa using lintegral_mono (μ:=G.ν x a) (g:=fun _ => 1)
      (fun u => ih (G.next x a) (t-G.d x a-u))

theorem time (n : ℕ) (x : S) : Monotone (G.hit n x) := by
  induction n generalizing x with
  | zero =>
    intro s t h
    rw [hit,hit];split_ifs <;> simp;grind
  | succ n ih =>
    intro s t h
    rw [hit,hit]
    split
    · split_ifs <;> simp;grind
    exact Finset.sum_le_sum fun a _ => lintegral_mono fun u =>
      ih _ (by linarith)

theorem steps (x : S) (t : ℝ) : Monotone (fun n => G.hit n x t) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x t with
  | zero =>
    by_cases h : x ∈ G.live <;> simp [hit,h]
  | succ n ih =>
    rw [hit,hit]
    split
    · exact le_rfl
    exact Finset.sum_le_sum fun a _ => lintegral_mono fun u =>
      ih _ _

inductive Walk : ℕ → S → ℝ → Bool → Prop
  | stop {n x} (ok : x ∈ G.live) : Walk n x 0 false
  | edge {n x a d j} (outer : x ∉ G.live) (pos : 0 < G.ν x a univ)
      (path : Walk n (G.next x a) d j) :
      Walk (n+1) x (G.d x a + d) (G.random x a || j)

def fits (d t : ℝ) (j : Bool) := d ≤ t ∧ (j = true → d < t)


theorem branch (x : S) (a : A) (n : ℕ) (t : ℝ) :
    0 < (∫⁻ u, G.hit n (G.next x a) (t-G.d x a-u) ∂G.ν x a) ↔
      0 < G.ν x a univ ∧ ∃ u : ℝ, fits 0 u (G.random x a) ∧
        0 < G.hit n (G.next x a) (t-G.d x a-u) := by
  let f (u : ℝ) := G.hit n (G.next x a) (t-G.d x a-u)
  have he : Measurable f := (G.time n _).measurable.comp (by fun_prop :
    Measurable fun u : ℝ => t-G.d x a-u)
  rw [lintegral_pos_iff_support he]
  constructor
  · intro h
    refine ⟨h.trans_le (measure_mono (subset_univ _)),?_⟩
    by_contra hb
    have hu : ∀ᵐ u ∂G.ν x a, fits 0 u (G.random x a) := by
      cases h' : G.random x a
      · filter_upwards [G.atom x a h'] with u hu; simp [fits,hu]
      filter_upwards [G.clock x a h'] with u hu; simp [fits,hu,hu.le]
    have hz : f =ᵐ[G.ν x a] 0 := by
      filter_upwards [hu] with u hu
      exact le_zero_iff.mp (le_of_not_gt fun h' => hb ⟨u,hu,h'⟩)
    exact ((lintegral_pos_iff_support he).mpr h).ne' ((lintegral_eq_zero_iff he).mpr hz)
  rintro ⟨hp,u,hu,h⟩
  have hh : Iic u ⊆ Function.support f := by
    intro v hv
    exact (h.trans_le (G.time n _ (sub_le_sub_left hv _))).ne'
  apply lt_of_lt_of_le _ (measure_mono hh)
  cases hv : G.random x a
  · have hm : ∀ᵐ z ∂G.ν x a, z ∈ Iic u := by
      filter_upwards [G.atom x a hv] with z hz
      exact hz ▸ hu.1
    rwa [measure_congr (show Iic u =ᵐ[G.ν x a] univ by
      filter_upwards [hm] with z hz;exact propext (iff_of_true hz (mem_univ z)))]
  exact (G.early x a hv hp u (hu.2 hv)).trans_le (measure_mono (fun _ hz => hz.2.le))


theorem supported (n : ℕ) (x : S) (t : ℝ) :
    0 < G.hit n x t ↔ ∃ d j, G.Walk n x d j ∧ fits d t j := by
  induction n generalizing x t with
  | zero =>
    rw [hit]
    constructor
    · intro h
      split at h
      · rename_i he;exact ⟨0,false,.stop he.1,he.2,by simp⟩
      exact False.elim (lt_irrefl _ h)
    rintro ⟨d,j,hw,hf⟩
    cases hw with
    | stop h => simp [h,hf.1]
  | succ n ih =>
    rw [hit]
    by_cases h : x ∈ G.live
    · rw [if_pos h]
      constructor
      · intro hh
        split at hh
        · rename_i he;exact ⟨0,false,.stop h,he,by simp⟩
        exact False.elim (lt_irrefl _ hh)
      rintro ⟨d,j,hw,hf⟩
      cases hw with
      | stop => simp [hf.1]
      | edge h' => exact False.elim (h' h)
    rw [if_neg h]
    constructor
    · intro he
      have hh : ∃ a, 0 < (∫⁻ u, G.hit n (G.next x a) (t-G.d x a-u) ∂G.ν x a) := by
        by_contra hb
        push Not at hb
        exact he.ne' (Finset.sum_eq_zero fun a _ => le_zero_iff.mp (hb a))
      obtain ⟨a,ha⟩ := hh
      obtain ⟨hp,u,hu,hh⟩ := (G.branch x a n t).mp ha
      obtain ⟨d,j,hw,hf⟩ := (ih _ _).mp hh
      refine ⟨_,_,.edge h hp hw,by linarith [hf.1,hu.1],?_⟩
      intro hk
      rcases Bool.or_eq_true _ _ |>.mp hk with ht|ht
      · linarith [hu.2 ht,hf.1]
      linarith [hu.1,hf.2 ht]
    rintro ⟨d,j,hw,hf⟩
    cases hw with
    | stop he => exact False.elim (h he)
    | @edge n x a d j _ hp path =>
      apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun a =>
        ∫⁻ u, G.hit n (G.next x a) (t-G.d x a-u) ∂G.ν x a)
        (fun _ _ => zero_le _) (Finset.mem_univ a))
      refine (G.branch x a n t).mpr ⟨hp,?_⟩
      by_cases hj : (G.random x a || j) = true
      · let u := (t-G.d x a-d)/2
        have hu : 0 < u := by unfold u;linarith [hf.2 hj]
        exact ⟨u,⟨hu.le,fun _ => hu⟩,(ih _ _).mpr ⟨d,j,path,
          by unfold u;linarith [hf.2 hj],fun _ => by unfold u;linarith [hf.2 hj]⟩⟩
      simp only [Bool.or_eq_true,not_or] at hj
      exact ⟨0,⟨le_rfl,fun hh => False.elim (hj.1 hh)⟩,(ih _ _).mpr ⟨d,j,path,
        by linarith [hf.1],fun hh => False.elim (hj.2 hh)⟩⟩

def mass (x : S) (t : ℝ) := ⨆ n, G.hit n x t

theorem deadline (x : S) (t : ℝ) :
    0 < G.mass x t ↔ ∃ n d j, G.Walk n x d j ∧ fits d t j := by
  simp only [mass,lt_iSup_iff,supported]

theorem irreversible (x : S) :
    (∀ t, G.mass x t = 0) ↔ ¬∃ n d j, G.Walk n x d j := by
  constructor
  · rintro h ⟨n,d,j,hw⟩
    have hh := (G.deadline x (d+1)).mpr ⟨n,d,j,hw,by linarith,fun _ => by linarith⟩
    rw [h] at hh
    exact lt_irrefl _ hh
  intro h t
  exact le_zero_iff.mp (le_of_not_gt fun hh => by
    obtain ⟨n,d,j,hw,_⟩ := (G.deadline x t).mp hh
    exact h ⟨n,d,j,hw⟩)

end Graph
end RenewableSelfRevision.Hardware.Restart

namespace RenewableSelfRevision.Hardware.Restart
open RenewableSelfRevision.Learning RenewableSelfRevision.Predictor

/-- Killed positive-rate branch, possibly shuttered after w.
The CDF data concern the channel's subprobability, without
conditioning on it beating the competing clocks. -/
theorem exponential {ν : Measure ℝ} {w k b : ℝ} (hw : 0 < w) (hk : 0 < k) (hb : 0 ≤ b)
    (h : ∀ t, 0 < t → t ≤ w → ν (Ioo 0 t) = ENNReal.ofReal (repair k b t)) :
    ∀ δ, 0 < δ → 0 < ν (Ioo 0 δ) := by
  intro δ hδ
  let t := min δ w
  have ht := lt_min hδ hw
  refine lt_of_lt_of_le ?_ (measure_mono
    (Ioo_subset_Ioo le_rfl (show t ≤ δ from min_le_left ..)))
  rw [h t ht (min_le_right ..)]
  exact ENNReal.ofReal_pos.mpr (repair_range hk hb ht).1

/-- The state must preserve the boundary and causal identity when the
restart graph is formed. A live state gives the zero-step path. -/
theorem alive {S A : Type} [Fintype A] (G : Graph S A) (s : S) (h : s ∈ G.live) :
    G.mass s 0 = 1 := by
  refine le_antisymm (iSup_le (fun n => G.bounded n s 0)) ?_
  exact le_trans (show 1 ≤ G.hit 0 s 0 by simp [Graph.hit,h]) (le_iSup (fun n => G.hit n s 0) 0)

/-- A wall identifier is external to the material register and is
never rewritten on a successful path. The current record of an operative
tip can change. Independent replicates with the same inputs can record
identical values regardless of the labels on their physical walls. -/
def run (wall : ℕ) (p : Lane.Site) (s : Lane.Bay) (w : List Lane.Act) :=
  (Lane.run p s w).map (fun t => (wall,t))

theorem independent (i j : ℕ) (hne : i ≠ j) (p : Lane.Site) (u v : Lane.Word)
    (hp : p.constructor = true) (hv : v.marks.length = p.width)
    (hn : p.neighbour = true) (h : u.tip ≠ v.tip) :
    let a := run i p (Lane.ready u) (Lane.shift v)
    let b := run j p (Lane.ready u) (Lane.shift v)
    a.map Prod.fst = some i ∧ a.map (fun x => x.2.front.tip) ≠ some u.tip ∧
    a.map Prod.fst ≠ b.map Prod.fst ∧
    ∀ {V : Type} (f : Lane.Bay → V), a.map (f ∘ Prod.snd) = b.map (f ∘ Prod.snd) := by
  simp only [run,(Lane.turnover u v hp hv hn).1, Option.map_some]
  simp [Lane.ready,h.symm,hne]

end RenewableSelfRevision.Hardware.Restart
