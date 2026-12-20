import RenewableSelfRevision.FluidAudit.Scaling
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

variable {D T a L : ℝ} {e : ℝ → ℝ}
def M (L : ℝ) := 2*L+1
def value (L a t : ℝ) := a * exp (M L*t)
theorem inside (hL : 0 ≤ L) (ha : 0 ≤ a) (_ht : 0 ≤ T) :
    L * (∫ t in (0:ℝ)..T, value L a t) ≤ value L (a/2) T := by
  have hp : 0 < M L := by unfold M;linarith
  have hc : Continuous (value L a) := by unfold value; fun_prop
  have hd : (∫ t in (0:ℝ)..T, value L a t) =
      value L a T/M L - value L a 0/M L := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t => value L a t / M L) (fun t _ => ?_) (hc.intervalIntegrable _ _)
    convert ((PeriodAudit.scalar (M L) t).const_mul a).div_const (M L) using 1
    unfold value;field_simp
  rw [hd]
  unfold value
  have he : 0 ≤ a*exp (M L*T) := by positivity
  have hs : 0 ≤ a*exp (M L*0)/M L := by positivity
  calc
    _ ≤ L*(a*exp (M L*T)/M L) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hs) hL
    _ ≤ _ := by
      rw [←mul_div_assoc,div_le_iff₀ hp]
      unfold M at *
      nlinarith

theorem bounded (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hi : ∀ t ∈ Icc 0 T, IntervalIntegrable e volume 0 t)
    (hg : ∀ t ∈ Icc 0 T, e t ≤ a + L*(∫ u in (0:ℝ)..t, e u))
    (hD : 0 ≤ D) (hm : ∀ t ∈ Icc 0 T, e t ≤ D) (t : ℝ) (ht : t ∈ Icc 0 T) :
    e t ≤ value L (2*a) t := by
  have hv : 0 < M L := by unfold M; linarith
  have hh (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      e s ≤ value L (2*a+(1/2)^n*D) s := by
    induction n generalizing s with
    | zero =>
      have hx := one_le_exp_iff.mpr (mul_nonneg hv.le hs.1)
      simp only [value,pow_zero,one_mul]
      exact (hm s hs).trans ((le_add_of_nonneg_left (by positivity : 0 ≤ 2*a)).trans
        (le_mul_of_one_le_right (by positivity) hx))
    | succ n ih =>
      let y : ℝ := 2*a + (1/2)^n*D
      have hy : 0 ≤ y := by unfold y; positivity
      have hc : Continuous (value L y) := by unfold value; fun_prop
      have hx : (∫ u in (0:ℝ)..s, e u) ≤ (∫ u in (0:ℝ)..s, value L y u) :=
        intervalIntegral.integral_mono_on hs.1 (hi _ hs) (hc.intervalIntegrable _ _)
          (fun u hu => ih u ⟨hu.1,hu.2.trans hs.2⟩)
      refine (hg _ hs).trans ((add_le_add_left ((mul_le_mul_of_nonneg_left hx hL).trans
        (inside hL hy hs.1)) a).trans ?_)
      have hz := le_mul_of_one_le_right ha (one_le_exp_iff.mpr (mul_nonneg hv.le hs.1))
      unfold value y
      rw [pow_succ]
      linarith
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
     (by norm_num)).mul_const D).const_add (2*a)
  rw [zero_mul,add_zero] at hz
  exact ge_of_tendsto (hz.mul_const (exp (M L*t))) (Eventually.of_forall (fun n => hh n t ht))

end RenewableSelfRevision.FluidAudit
