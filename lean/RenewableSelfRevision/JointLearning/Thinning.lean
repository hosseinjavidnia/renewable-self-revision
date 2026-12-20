import RenewableSelfRevision.JointLearning.Shortage
import RenewableSelfRevision.Commit.Acquisition

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor

/-- A trial may carry arbitrary internal latent outcomes, including the
regime and path-dependent death. Only the admission flag and the observed
outcome enter this statistical calculation. -/
structure Window (X Y : Type*) [Fintype X] where
  density : X → ℝ
  law : Law density
  enters : X → Prop
  report : X → Y

namespace Window
variable {X Y : Type*} [Fintype X] (W : Window X Y)
    {N n : ℕ}

def observe (f : Y → ℝ) :=
  ∑ x, if W.enters x then W.density x * f (W.report x) else 0
def entry := W.observe (fun _ => 1)
def marked (y : Y) := W.observe (fun z => if z=y then 1 else 0) / W.entry

theorem entry_bounds : W.entry ∈ Set.Icc 0 1 := by
  refine ⟨sum_nonneg fun x _ => ?_, le_trans (sum_le_sum (g:=W.density) ?_) W.law.sum.le⟩
  · split
    · simpa using W.law.nn x
    exact le_rfl
  intro x _
  split
  · simp
  exact W.law.nn x

theorem marked_law [Fintype Y] (he : 0 < W.entry) : Law W.marked := by
  constructor
  · intro y
    apply div_nonneg _ he.le
    apply sum_nonneg
    intro x _
    split
    · exact mul_nonneg (W.law.nn x) (by dsimp only;split <;> norm_num)
    exact le_rfl
  unfold marked observe
  rw [←sum_div,sum_comm]
  refine Eq.trans ?_ (div_self he.ne')
  congr 1
  unfold entry observe
  apply sum_congr rfl
  intro x _
  by_cases hx : W.enters x <;> simp [hx]

theorem excluded :
    ∑ x, (if W.enters x then 0 else W.density x) = 1-W.entry := by
  rw [← W.law.sum,entry,observe,←sum_sub_distrib]
  exact sum_congr rfl fun x _ => by split <;> simp

def trial (A : Finset (Fin N)) (f : Fin N → Y → ℝ) (i : Fin N) (x : X) :=
  if i ∈ A then if W.enters x then W.density x * f i (W.report x) else 0
  else if W.enters x then 0 else W.density x

theorem pattern (A : Finset (Fin N)) (f : Fin N → Y → ℝ) (he : 0 < W.entry) :
    ∑ x : Fin N → X, (∏ i, W.trial A f i (x i)) =
      Response.Cycles.weight W.entry A * ∏ i ∈ A, W.observe (f i) / W.entry := by
  rw [←Fintype.prod_sum (W.trial A f),Response.Cycles.independent]
  rw [show (∏ i ∈ A, W.observe (f i) / W.entry) =
    ∏ i, if i ∈ A then W.observe (f i)/W.entry else 1 by rw [←prod_filter];simp]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp only [trial,if_pos hi,mul_div_cancel₀ _ he.ne']
    rfl
  simp only [trial,if_neg hi,mul_one,W.excluded]

def locations (A : Finset (Fin N)) (h : n ≤ A.card) : Fin n ↪o Fin N :=
  (Fin.castLEOrderEmb h).trans (A.orderEmbOfFin rfl)

def queries (A : Finset (Fin N)) (h : n ≤ A.card) (y : Fin n → Y) : Fin N → Y → ℝ :=
  Function.extend (locations A h)
    (fun j z => if z = y j then 1 else 0) (fun _ _ => 1)

theorem first_entries (A : Finset (Fin N)) (h : n ≤ A.card)
    (y : Fin n → Y) (he : 0 < W.entry) :
    (∑ x : Fin N → X, ∏ i, W.trial A (queries A h y) i (x i)) =
      Response.Cycles.weight W.entry A * ∏ j, W.marked (y j) := by
  rw [W.pattern _ _ he]
  congr 1
  have hs : Finset.univ.image (locations A h) ⊆ A := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact A.orderEmbOfFin_mem rfl _
  rw [←prod_subset hs,prod_image (locations A h).injective.injOn]
  · apply prod_congr rfl
    intro j _
    rw [queries,(locations A h).injective.extend_apply]
    rfl
  intro i _ hi
  rw [queries,Function.extend_apply' _ _ _ (by simpa using hi)]
  exact div_self he.ne'

theorem entry_pattern (A : Finset (Fin N)) (he : 0 < W.entry) :
    (∑ x : Fin N → X, ∏ i, W.trial A (fun _ _ => 1) i (x i)) =
      Response.Cycles.weight W.entry A := by
  rw [W.pattern _ _ he]
  simp only [show W.observe (fun _ => 1) = W.entry from rfl,div_self he.ne',prod_const_one,mul_one]

theorem short_law (n : ℕ) (he : 0 < W.entry) :
    (∑ A : Finset (Fin N), if A.card < n then
      ∑ x : Fin N → X, ∏ i, W.trial A (fun _ _ => 1) i (x i) else 0) =
      shortage W.entry N n := by simp_rw [W.entry_pattern _ he];rfl

theorem support (y : Y) (hp : 0 < W.marked y) :
    ∃ x, W.enters x ∧ W.report x = y ∧ 0 < W.density x := by
  by_contra! h
  have hh : W.observe (fun z => if z=y then 1 else 0) ≤ 0 := by
    refine sum_nonpos fun x _ => ?_
    by_cases he : W.enters x
    · by_cases hf : W.report x = y
      · simpa [he,hf] using h x he hf
      simp [he,hf]
    simp [he]
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg hh W.entry_bounds.1)

theorem realised (y : Fin n → Y) (hp : 0 < ∏ i, W.marked (y i)) [Fintype Y]
    (he : 0 < W.entry) :
    ∃ x : Fin n → X, (∀ i, W.enters (x i) ∧ W.report (x i) = y i) ∧
      0 < ∏ i, W.density (x i) := by
  have hi (i : Fin n) : 0 < W.marked (y i) := by
    refine ((W.marked_law he).nn _).lt_of_ne (Ne.symm (fun h => hp.ne' ?_))
    exact prod_eq_zero (mem_univ i) h
  choose x hx hv hp' using fun i => W.support (y i) (hi i)
  exact ⟨x,fun i => ⟨hx i,hv i⟩,prod_pos (fun i _ => hp' i)⟩

end Window
end RenewableSelfRevision.JointLearning



