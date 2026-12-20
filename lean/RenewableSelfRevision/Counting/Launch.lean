import RenewableSelfRevision.Counting.Passage

/-! Binding the first-hit law to paid launch. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Matrix Predictor
open scoped Matrix.Norms.Operator Classical
variable {S A : Type*} [Fintype S] [Fintype A]
  (Q : Matrix A A ℝ) (B : Matrix A S ℝ) {t : ℝ}
open Finset

structure Arrival (Q : Matrix A A ℝ) (B : Matrix A S ℝ) : Prop where
  leave : ∀ i j, i ≠ j → 0 ≤ Q i j
  count : ∀ i j, 0 ≤ B i j
  loss : ∀ i, ∑ j, Q i j + ∑ j, B i j ≤ 0

structure Paid (L : Matrix S A ℝ) : Prop where
  nn : ∀ i j, 0 ≤ L i j
  cap : ∀ i, ∑ j, L i j ≤ 1

variable (L : Matrix S A ℝ)
def returnLaw (t : ℝ) := L * upperRight (flow (generator Q B) t)

theorem by_deadline (ht : 0 ≤ t) :
    returnLaw Q B L t = L * ∫ s in (0:ℝ)..t, flow Q s * B := by
  rw [returnLaw, first_return _ _ ht]

theorem no_idle : returnLaw Q B L 0 = 0 := by
  simp [by_deadline Q B L (le_refl 0)]

variable {Q B L}
theorem Arrival.killed (h : Arrival Q B) : Killed (generator Q B) := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp [generator,h.count]
    exact h.leave _ _
  intro i
  cases i with
  | inl i => simpa [generator,Fintype.sum_sum_type] using h.loss i
  | inr i => simp [generator,Fintype.sum_sum_type]

theorem Arrival.subkernel (h : Arrival Q B) (ht : 0 ≤ t) :
    Paid (upperRight (flow (generator Q B) t)) := by
  have he := h.killed.subkernel ht
  constructor
  · exact fun i j => he.nn (.inl i) (.inr j)
  intro i
  have hu := he.rows (.inl i)
  rw [Fintype.sum_sum_type] at hu
  exact le_trans (le_add_of_nonneg_left (sum_nonneg fun j _ => he.nn _ _)) hu

theorem Arrival.returns (h : Arrival Q B) (p : Paid L) (ht : 0 ≤ t) :
    Subkernel (returnLaw Q B L t) := by
  have he := h.subkernel ht
  constructor
  · intro i j
    rw [returnLaw, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (p.nn _ _) (he.nn _ _)
  intro i
  simp only [returnLaw,Matrix.mul_apply]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (p.cap i)
  intro k _
  rw [← mul_sum]
  exact mul_le_of_le_one_right (p.nn _ _) (he.cap _)

end RenewableSelfRevision.Counting
