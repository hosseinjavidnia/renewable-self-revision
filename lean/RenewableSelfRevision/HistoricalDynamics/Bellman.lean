import RenewableSelfRevision.HistoricalDynamics.Selection

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics

/-- S contains the active states only. Missing row mass goes to failure.
Duplicate enabled actions pad the finite state-specific menus. -/
structure Network (S A : Type*) [Fintype S] where
  P : S → A → S → ℝ
  pos : ∀ x a y, 0 ≤ P x a y
  sub : ∀ x a, ∑ y, P x a y ≤ 1

namespace Network
open Filter Topology Finset
variable {S A : Type*} [Fintype S] (N : Network S A)

def row (x : S) (a : A) (f : S → ℝ) : ℝ := ∑ y, N.P x a y * f y

theorem rowMono (x : S) (a : A) {f g : S → ℝ} (h : ∀ y, f y ≤ g y) :
    N.row x a f ≤ N.row x a g :=
  Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (N.pos x a y))

theorem rowOne (x : S) (a : A) : N.row x a (fun _ => 1) ≤ 1 := by
  simpa [row] using N.sub x a

theorem rowLimit (x : S) (a : A) {f : ℕ → S → ℝ} {g : S → ℝ}
    (h : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    Tendsto (fun n => N.row x a (f n)) atTop (𝓝 (N.row x a g)) :=
  tendsto_finset_sum _ (fun y _ => (h y).const_mul _)

variable [Fintype A] [Nonempty A]

def best (f : S → ℝ) (x : S) : A :=
  Classical.choose (univ.exists_max_image (fun a => N.row x a f) univ_nonempty)

def B (f : S → ℝ) (x : S) := N.row x (N.best f x) f

theorem rowBest (f : S → ℝ) (x : S) (a : A) : N.row x a f ≤ N.B f x :=
  (Classical.choose_spec (univ.exists_max_image (fun b => N.row x b f) univ_nonempty)).2 a (mem_univ _)

theorem BMono {f g : S → ℝ} (h : ∀ y, f y ≤ g y) (x : S) : N.B f x ≤ N.B g x :=
  (N.rowMono x _ h).trans (N.rowBest g x _)

def V : ℕ → S → ℝ
  | 0 => fun _ => 1
  | n+1 => N.B (V n)

theorem Vpos (n : ℕ) (x : S) : 0 ≤ N.V n x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    exact sum_nonneg (fun y _ => mul_nonneg (N.pos x _ y) (ih y))

theorem Vanti (x : S) : Antitone (fun n => N.V n x) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  induction n generalizing x with
  | zero => exact N.rowOne x _
  | succ n ih => exact N.BMono ih x

theorem Vle (n : ℕ) (x : S) : N.V n x ≤ 1 := N.Vanti x (Nat.zero_le n)

def v (x : S) : ℝ := ⨅ n, N.V n x

theorem limit (x : S) : Tendsto (fun n => N.V n x) atTop (𝓝 (N.v x)) :=
  tendsto_atTop_ciInf (N.Vanti x) ⟨0,by rintro _ ⟨n,rfl⟩; exact N.Vpos n x⟩

theorem bounded (x : S) : 0 ≤ N.v x ∧ N.v x ≤ 1 :=
  ⟨ge_of_tendsto (N.limit x) (Eventually.of_forall (fun n => N.Vpos n x)),
    le_of_tendsto (N.limit x) (Eventually.of_forall (fun n => N.Vle n x))⟩

theorem fixed (x : S) : N.v x = N.B N.v x := by
  have ht := (N.limit x).comp (tendsto_add_atTop_nat 1)
  apply le_antisymm
  · by_contra! h
    obtain ⟨c,hc,hc'⟩ := exists_between h
    have hu : ∀ᶠ n in atTop, ∀ a, N.row x a (N.V n) < c := by
      exact eventually_all.mpr (fun a => (N.rowLimit x a (f := N.V) N.limit).eventually
        (gt_mem_nhds ((N.rowBest N.v x a).trans_lt hc)))
    obtain ⟨n,hn,hn'⟩ := (hu.and (ht.eventually (lt_mem_nhds hc'))).exists
    exact (hn (N.best (N.V n) x)).not_ge hn'.le
  · exact le_of_tendsto_of_tendsto (N.rowLimit x _ (f := N.V) N.limit) ht
      (Eventually.of_forall (fun n => N.rowBest (N.V n) x _))

omit [Fintype A] [Nonempty A] in
theorem rowEquality (x : S) (a : A) {f : S → ℝ} (hf : ∀ y, f y ≤ 1) :
    N.row x a f = 1 ↔ (∑ y, N.P x a y) = 1 ∧ ∀ y, 0 < N.P x a y → f y = 1 := by
  have hp : ∀ y ∈ univ, N.P x a y * f y ≤ N.P x a y :=
    fun y _ => mul_le_of_le_one_right (N.pos x a y) (hf y)
  constructor
  · intro h
    have hh := le_antisymm (N.sub x a) (h ▸ show N.row x a f ≤ ∑ y, N.P x a y from
      Finset.sum_le_sum hp)
    refine ⟨hh, fun y hy => le_antisymm (hf y) ?_⟩
    have hc := (Finset.sum_eq_sum_iff_of_le hp).mp (h.trans hh.symm) y (mem_univ y)
    exact (le_of_mul_le_mul_left (by simpa using hc.ge) hy)
  · rintro ⟨hs,h⟩
    rw [row, ← hs]
    apply Finset.sum_congr rfl
    intro y _
    rcases (N.pos x a y).eq_or_lt with hz | hz
    · simp [← hz]
    simp [h y hz]

end Network
end RenewableSelfRevision.HistoricalDynamics
