import RenewableSelfRevision.Multiplier.Prediction
import RenewableSelfRevision.Multiplier.Continuous

/-!
# Reduction of the vector price supremum to a scalar parameter

Every strictly suboptimal comparison is surpassed by price zero or by a
price with positive resource drift. This retains the one-sided statement
even in the case of perfect prediction.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Robin Set Real
open scoped InnerProductSpace

def score (v m t : ℝ) := m^2/(2*v) + v/2*eigen (m/v) - t/2

theorem score_eq {v p : ℝ} (hv : 0 < v) (hp : 0 < p) (m : ℝ) :
    score v m (m^2/p) = v/2 * value (p/v) (m/v) := by
  rw [score,value]
  field_simp
  ring

theorem score_zero (v : ℝ) : score v 0 0 = v/2 * (π^2/4) := by simp [score,eigen_zero]

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A : V →ₗ[ℝ] H) (x : H)

def gain (z : V) := score (‖x‖^2) ⟪x,A z⟫_ℝ (‖A z‖^2)

def optimum := ‖x‖^2/2 * K (fraction A x)

omit [FiniteDimensional ℝ H] in
theorem gain_zero : gain A x 0 = ‖x‖^2/2 * (π^2/4) := by
  simp [gain,score_zero]

theorem gain_bound (hv : 0 < ‖x‖^2) (z : V) : gain A x z ≤ optimum A x := by
  rcases (show 0 ≤ explained A x from sq_nonneg _).eq_or_lt with he|he
  · have hm := (no_prediction A x).mp he.symm z
    rw [optimum,fraction,← he,zero_div,K_zero,← gain_zero A x,gain,gain,hm,
      map_zero,inner_zero_right,norm_zero,score,score]
    nlinarith [sq_nonneg ‖A z‖]
  · have hq : 0 < fraction A x := div_pos he hv
    have hu := mul_le_mul_of_nonneg_left
      (all_le_K hq (fraction_range A x).2 (⟪x,A z⟫_ℝ / ‖x‖^2)) (half_pos hv).le
    rw [fraction,← score_eq hv he] at hu
    refine le_trans ?_ hu
    rw [gain,score,score]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      ((div_le_iff₀' he).mpr (cauchy A x z)) (by norm_num)) _

theorem target_price (hv : 0 < ‖x‖^2) (he : 0 < explained A x) {b : ℝ} (hb : 0 < b) :
    ∃ z, 0 < ⟪x,A z⟫_ℝ ∧ gain A x z = ‖x‖^2/2 * value (fraction A x) b := by
  obtain ⟨z,hz,hz',_⟩ := optimal_price A x he (b*‖x‖^2)
  exact ⟨z,hz.symm ▸ mul_pos hb hv, by
    rw [gain,hz,hz',score_eq hv he,mul_div_cancel_right₀ _ hv.ne']; rfl⟩

theorem gain_above (hv : 0 < ‖x‖^2) {t : ℝ} (ht : t < optimum A x) :
    ∃ z, (z = 0 ∨ 0 < ⟪x,A z⟫_ℝ) ∧ t < gain A x z := by
  by_cases h : t < gain A x 0
  · exact ⟨0,Or.inl rfl,h⟩
  have he : 0 < explained A x := by
    refine (show 0 ≤ explained A x from sq_nonneg _).lt_of_ne fun hz => ?_
    rw [optimum,fraction,← hz,zero_div,K_zero,← gain_zero A x] at ht
    exact h ht
  by_contra! hno
  apply ht.not_ge
  rw [optimum,← le_div_iff₀' (half_pos hv)]
  refine K_le (div_pos he hv) fun b hb => (le_div_iff₀' (half_pos hv)).mpr ?_
  rcases hb.eq_or_lt with rfl|hb
  · rw [value_zero,← gain_zero A x]
    exact le_of_not_gt h
  obtain ⟨z,hz,hg⟩ := target_price A x hv he hb
  exact hg.symm.trans_le (hno z (Or.inr hz))

theorem optimum_eq (hv : 0 < ‖x‖^2) : (⨆ z, gain A x z) = optimum A x :=
  ciSup_eq_of_forall_le_of_forall_lt_exists_gt (gain_bound A x hv) fun _ ht => by
    obtain ⟨z,_,hz⟩ := gain_above A x hv ht
    exact ⟨z,hz⟩

theorem optimum_achieved (hv : 0 < ‖x‖^2) (hq : fraction A x < 1) :
    ∃ z, (z = 0 ∨ 0 < ⟪x,A z⟫_ℝ) ∧ gain A x z = optimum A x := by
  rcases (show 0 ≤ explained A x from sq_nonneg _).eq_or_lt with he|he
  · exact ⟨0,Or.inl rfl,by rw [gain_zero,optimum,fraction,← he,zero_div,K_zero]⟩
  obtain ⟨b,hb,hb'⟩ := K_attained (div_pos he hv) hq
  obtain ⟨z,hz,hg⟩ := target_price A x hv he hb
  exact ⟨z,Or.inr hz,hg.trans (congrArg (‖x‖^2/2 * ·) hb'.symm)⟩

theorem no_optimizer (hv : 0 < ‖x‖^2) (hq : fraction A x = 1) (z : V) :
    gain A x z < optimum A x := by
  have he : 0 < explained A x := by
    rw [fraction,div_eq_iff hv.ne',one_mul] at hq
    exact hq.symm ▸ hv
  have hh : gain A x z ≤ ‖x‖^2/2 * value (fraction A x) (⟪x,A z⟫_ℝ / ‖x‖^2) := by
    rw [fraction,← score_eq hv he,gain,score,score]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      ((div_le_iff₀' he).mpr (cauchy A x z)) (by norm_num)) _
  refine hh.trans_lt ?_
  rw [optimum,hq,K_one]
  exact mul_lt_mul_of_pos_left (value_lt_pi one_pos le_rfl _) (half_pos hv)

end RenewableSelfRevision.Multiplier

