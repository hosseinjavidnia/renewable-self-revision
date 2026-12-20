import Mathlib.Analysis.Complex.ExponentialBounds
import RenewableSelfRevision.Response.HalfNormal
import RenewableSelfRevision.JointLearning.Validation

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Response Response.Assay MeasureTheory

theorem log10_upper : log 10 < 2.3025851 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem log2pi_upper : log (2*π) < 1.83788 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  refine lt_of_lt_of_le (b:=6.283186) (by linarith [Real.pi_lt_d6]) ?_
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 16)
  norm_num [Finset.sum_range_succ,Nat.factorial]

def bandFloor := 1/64 * (2/√(2*π) * exp (-1/2048))

theorem band_floor : bandFloor ≤ (half 1).real (band (1/16)) := by
  letI := half_probability (show (0:ℝ)<1 by norm_num)
  let A := band (1/16)
  have he : (half 1).real A = ∫ z in A, halfDensity 1 z := by
    have hh := half_integral (show (0:ℝ)<1 by norm_num) (A.indicator (fun _ => 1))
    have hm : MeasurableSet A := measurableSet_Icc
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at hh
    have hs : A ⊆ Ioi 0 := fun _ hz => lt_of_lt_of_le (by norm_num) hz.1
    rw [hh]
    simp_rw [← Set.indicator_mul_right]
    rw [setIntegral_indicator hm,inter_eq_self_of_subset_right hs]
    simp
  rw [he]
  have hc : IsCompact A := isCompact_Icc
  have ht := setIntegral_mono_on (μ:=volume) (s:=A)
    (f:=fun _ => 2/√(2*π) * exp (-1/2048)) (g:=halfDensity 1)
    (continuous_const.continuousOn.integrableOn_compact hc)
    ((show Continuous (halfDensity 1) by unfold halfDensity;fun_prop).continuousOn.integrableOn_compact hc)
    measurableSet_Icc
  rw [setIntegral_const,smul_eq_mul,show volume.real A = 1/64 by
    rw [show A=Icc ((1:ℝ)/16/4) (1/16/2) by rfl,Real.volume_real_Icc];norm_num] at ht
  apply ht
  intro z hz
  simp only [halfDensity,one_mul,one_pow,mul_one]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have he' : z^2 ≤ ((1:ℝ)/16/2)^2 :=
    pow_le_pow_left₀ (by linarith [hz.1]) hz.2 2
  linarith

theorem band_log : log ((2:ℝ)/bandFloor) =
    6*log 2 + log (2*π)/2 + 1/2048 := by
  unfold bandFloor
  rw [show (64:ℝ)=2^6 by norm_num,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_sqrt (by positivity),Real.log_exp,Real.log_one]
  norm_num
  ring

theorem release_count {α : ℝ} (ha : 1/10^440 ≤ α) :
    32/(3*(1/16)^2)*(log (2/α)+log (1/(half 1).real (band (1/16)))) < 2780408 := by
  have hp : 0 < α := lt_of_lt_of_le (by positivity) ha
  have hh := Real.log_le_log (by positivity) ha
  rw [one_div,Real.log_inv,Real.log_pow] at hh
  have hf : 0 < bandFloor := by unfold bandFloor;positivity
  have hx := Real.log_le_log hf band_floor
  have he := band_log
  rw [Real.log_div (by norm_num) hf.ne'] at he
  rw [Real.log_div (by norm_num) hp.ne',one_div ((half 1).real (band (1/16))),Real.log_inv]
  norm_num at hh
  linarith [Real.log_two_lt_d9,log10_upper,log2pi_upper]

theorem all_high {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    (T : Response.Assay μ F) (k : ℕ) (ω : Ω)
    (hn : T.count k ω = 2^23) (hs : 2^23*(1/24-1/256) ≤ T.total k ω)
    {α : ℝ} (ha : 1/10^440 ≤ α) : 2/α ≤ T.mix (half 1) k ω := by
  letI := half_probability (show (0:ℝ)<1 by norm_num)
  have hh := (release_count ha).le.trans (show (2780408:ℝ) ≤ 2^23 by norm_num)
  have hp : 0 < α := lt_of_lt_of_le (by positivity) ha
  have hd : (0:ℝ)<1/16 := by norm_num
  exact (mix_threshold (half 1) hd hp (band_pos (by norm_num) hd) hh).trans
    (T.mix_lower _ (half_nn 1) hd (by positivity) _ _ hn (by linarith))

end RenewableSelfRevision.Report


