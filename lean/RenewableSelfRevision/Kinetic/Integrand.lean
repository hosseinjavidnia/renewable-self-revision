import RenewableSelfRevision.Kinetic.Markov

/-! The two orientations of the Volterra integral on [a,b]. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

variable {S : Type*} [Fintype S] {a b c t : ℝ} {Q : ℝ → Mat S}

abbrev Path (S : Type*) (a b : ℝ) := C(Icc a b, Mat S)

def extend (h : a ≤ b) (f : Path S a b) : C(ℝ,Mat S) :=
  ⟨fun t => f (projIcc a b h t),f.continuous.comp continuous_projIcc⟩

omit [Fintype S] in
theorem extend_mem (h : a ≤ b) (f : Path S a b) (ht : t ∈ Icc a b) :
    extend h f t = f ⟨t,ht⟩ := congrArg f (projIcc_of_mem h ht)

variable (d : Bool)

def start (a t : ℝ) := if d then a else t
def stop (b t : ℝ) := if d then t else b
def span (a b t : ℝ) := stop d b t-start d a t
def scale (a b c t : ℝ) := exp (c*span d a b t)
def stepSize (a b c t : ℝ) := c * scale d a b c t

theorem ordered (ht : t ∈ Icc a b) : start d a t ≤ stop d b t := by
  cases d
  · exact ht.2
  exact ht.1

theorem scale_pos (a b c t : ℝ) : 0 < scale d a b c t := exp_pos _

theorem attenuate (hc : 0 < c) (ht : t ∈ Icc a b) :
    (scale d a b c t)⁻¹ * (scale d a b c t - 1) ≤ 1 - exp (-(c*(b-a))) := by
  rw [mul_sub,inv_mul_cancel₀ (scale_pos _ _ _ _ _).ne',mul_one,scale,exp_neg]
  apply sub_le_sub_left
  rw [←one_div,←one_div]
  apply one_div_le_one_div_of_le
  · exact exp_pos _
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show span d a b t ≤ b-a by
      cases d <;> simp only [span,start,stop,Bool.false_eq_true,↓reduceIte] <;> linarith [ht.1,ht.2])
      hc.le)

theorem scale_continuous (a b c : ℝ) : Continuous (scale d a b c) := by
  unfold scale span stop start
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem step_continuous (a b c : ℝ) : Continuous (stepSize d a b c) :=
  continuous_const.mul (scale_continuous d a b c)

theorem mass (a b c t : ℝ) :
    (∫ u in start d a t..stop d b t, stepSize d a b c u) = scale d a b c t - 1 := by
  have hi := (step_continuous d a b c).intervalIntegrable (μ:=volume) (start d a t) (stop d b t)
  cases d
  · have he (x : ℝ) : HasDerivAt (fun u => -scale false a b c u)
        (stepSize false a b c x) x := by
      change HasDerivAt (fun u => -exp (c*(b-u))) (c * exp (c*(b-x))) x
      convert (((hasDerivAt_id' x).const_sub b).const_mul c).exp.neg using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => he x) hi]
    change -exp (c*(b-b)) - -exp (c*(b-t)) = exp (c*(b-t))-1
    rw [sub_self,mul_zero,exp_zero]
    ring
  have he (x : ℝ) : HasDerivAt (scale true a b c) (stepSize true a b c x) x := by
    change HasDerivAt (fun u => exp (c*(u-a))) (c * exp (c*(x-a))) x
    convert (((hasDerivAt_id' x).sub_const a).const_mul c).exp using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => he x) hi]
  change exp (c*(t-a)) - exp (c*(a-a)) = exp (c*(t-a))-1
  rw [sub_self,mul_zero,exp_zero]

def mix (P R : Mat S) := if d then P*R else R*P

theorem mix_stochastic {P R : Mat S} (hp : Stochastic P) (hr : Stochastic R) :
    Stochastic (mix d P R) := by
  cases d
  · exact hr.mul hp
  exact hp.mul hr

theorem mix_distance {P R U : Mat S} (hu : Stochastic U) :
    ‖mix d P U - mix d R U‖ ≤ ‖P-R‖ := by
  cases d
  · change ‖U*P-U*R‖ ≤ _
    rw [←mul_sub]
    exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hu.subkernel.norm)
  change ‖P*U-R*U‖ ≤ _
  rw [←sub_mul]
  exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hu.subkernel.norm)

def density (a b c : ℝ) (Q : ℝ → Mat S) (f : ℝ → Mat S) (t : ℝ) :=
  stepSize d a b c t • mix d (f t) (Step (Q t) c)

theorem density_integrable (a b : ℝ) (h : Bounded Q c) {f : ℝ → Mat S}
    (hf : Continuous f) (s t : ℝ) :
    IntervalIntegrable (density d a b c Q f) volume s t := by
  apply IntervalIntegrable.continuousOn_smul _ (step_continuous d a b c).continuousOn
  cases d
  · exact (h.integrable_step s t).mul_continuousOn hf.continuousOn
  exact (h.integrable_step s t).continuousOn_mul hf.continuousOn

end RenewableSelfRevision.Kinetic
