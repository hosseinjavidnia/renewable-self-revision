import RenewableSelfRevision.Tenure.Slot

noncomputable section
namespace RenewableSelfRevision.Tenure.Slot
open Matrix Filter Topology Formation Predictor Sparse
open scoped Classical Matrix.Norms.Operator
variable (K : Slot)

theorem at_age (P : Cohort K.ξ) (w : ℕ → Bool → ℝ)
    (h0 : w 0 true = 1) (he : ∀ i, 0 ≤ w 0 i)
    (hu : ∀ n j, ∑ i, w n i * K.law i j ≤ w (n+1) j)
    (hp : ∀ n, ∑ i, w n i ≤ P.p n)
    (n : ℕ) : ((K.law ^ n) *ᵥ 1) true ≤ P.p n := by
  have hh (n : ℕ) (j : Bool) : (K.law^n) true j ≤ w n j := by
    induction n generalizing j with
    | zero => cases j; simpa using he false; simp [h0]
    | succ n ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact (Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (ih i) (K.sub.nn i j))).trans (hu n j)
  exact (Finset.sum_le_sum (fun j _ => by simpa using hh n j :
    ∀ j ∈ Finset.univ, (K.law^n) true j * (1 : Bool → ℝ) j ≤ w n j)).trans (hp n)

theorem from_primed (P : Cohort K.ξ) (w : ℕ → Bool → ℝ)
    (h0 : w 0 true = 1) (he : ∀ i, 0 ≤ w 0 i)
    (hu : ∀ n j, ∑ i, w n i * K.law i j ≤ w (n+1) j)
    (hp : ∀ n, ∑ i, w n i ≤ P.p n) : K.time ≤ P.A := by
  let ν : Bool → ℝ := fun i => if i then 1 else 0
  have h (M : Matrix Bool Bool ℝ) : payoff ν M 1 = (M *ᵥ 1) true := by
    simp [payoff,ν,dotProduct]
  have hi : K.ξ ∈ Set.Ico (0:ℝ) 1 := ⟨K.hξ.1.le,K.hξ.2⟩
  have hs := @RenewableSelfRevision.Formation.rewards Bool _ _ instDecidableEqBool
    (eroded hi K.sub) ν 1
  simp_rw [h,K.formula,smul_pow,smul_mulVec,Pi.smul_apply,smul_eq_mul] at hs
  rw [←hs.tsum_eq]
  exact hs.summable.tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_left (K.at_age P w h0 he hu hp n) (pow_nonneg hi.1 n))
    (Cohort.finite hi P.bound)

theorem joint {x y : ℝ} (hx : K.b ≤ x) (hy : K.γ ≤ y) (i j : Bool) :
    K.law i j ≤ RenewableSelfRevision.Supply.one x K.u y K.q i j := by
  have hu := K.hu
  have hq := K.hq
  cases i <;> cases j <;> simp [law,RenewableSelfRevision.Supply.one]
  · exact mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hq.2)
  · exact mul_le_mul_of_nonneg_right hx hq.1
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hu.1)
      (sub_nonneg.mpr hq.2)
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hu.1) hq.1)

theorem paid_slide {s l u q c : ℝ} (hu : 0 < u) (hq : 0 < q) (hl : 0 < l) :
    (c < u*q*((l+l*s)/2) ↔ 2*c/(u*q*l)-1 < s) ∧
    (c < u*q*l*s ↔ c/(u*q*l) < s) := by
  have hh := mul_pos (mul_pos hu hq) hl
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hh,div_lt_iff₀ hh]
  exact ⟨by constructor <;> intro h <;> linarith,by rw [mul_comm s]⟩

end RenewableSelfRevision.Tenure.Slot
