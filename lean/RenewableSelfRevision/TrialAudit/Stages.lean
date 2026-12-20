import RenewableSelfRevision.TrialAudit.Waiting
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b d q β s p η θ : ℝ} {K : ℕ}

def divisor (b d q β : ℝ) (i : ℕ) := b+d+q+β*(i+1)
def step (a b d q β : ℝ) (i : ℕ) := a / divisor b d q β i

structure Population (A : ℕ → ℝ) (a b d q β : ℝ) (K : ℕ) : Prop where
  low : 0 < a
  high : ∀ i, i < K → 0 < divisor b d q β i
  flux : ∀ i, i < K → ∃ S total pick : ℝ → ℝ, S 0 = A i ∧ Waiting S total pick (A (i+1)) ∧
    ∀ u, 0 ≤ u → a*(i+1)*S u ≤ pick u ∧ total u ≤ divisor b d q β i*(i+1)*S u ∧
                      pick u ≤ total u

theorem Population.one {A : ℕ → ℝ} (h : Population A a b d q β K)
    {i : ℕ} (hi : i < K) : A i * step a b d q β i ≤ A (i+1) := by
  obtain ⟨S,total,pick,he,hw,hg⟩ := h.flux i hi
  have hh : 0 < (i:ℝ)+1 := by positivity
  have hs := hw.portion (mul_pos h.low hh) (mul_pos (h.high _ hi) hh)
    (fun u hu => (hg u hu).1) (fun u hu => (hg u hu).2.1) (fun u hu => (hg u hu).2.2)
  rw [he,mul_div_mul_right _ _ hh.ne'] at hs
  exact hs

theorem Population.path {A : ℕ → ℝ} (h : Population A a b d q β K)
    {y : ℝ} (hy : y ≤ A 0) :
    y * ∏ i ∈ Finset.range K, step a b d q β i ≤ A K := by
  suffices ∀ j ≤ K, y * ∏ i ∈ Finset.range j, step a b d q β i ≤ A j from this K le_rfl
  intro j hj
  induction j with
  | zero => simpa
  | succ i ih =>
    rw [Finset.prod_range_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hj))
      (div_pos h.low (h.high _ hj)).le).trans (h.one hj)

theorem foothold [Fintype ι] {E : ι → Set Ω} (hm : ∀ i, MeasurableSet (E i))
    (h : iIndepSet (fun i => (E i)ᶜ) μ)
    (hw : ∀ i, ∃ A, Population A a b d q β K ∧
      s*p^2*η*θ*(1/2) ≤ A 0 ∧ A K ≤ μ.real (E i)) :
    offered (Fintype.card ι) (s*p^2*η*θ*(1/2) * ∏ j ∈ Finset.range K, step a b d q β j)
      ≤ μ.real (⋃ i, E i) := by
  apply lower hm h
  intro i
  obtain ⟨A,hA,h0,hK⟩ := hw i
  exact (hA.path h0).trans hK

theorem Population.positive {A : ℕ → ℝ} (h : Population A a b d q β K) :
    0 < ∏ i ∈ Finset.range K, step a b d q β i :=
  Finset.prod_pos fun i hi => div_pos h.low (h.high i (Finset.mem_range.mp hi))

end RenewableSelfRevision.TrialAudit
