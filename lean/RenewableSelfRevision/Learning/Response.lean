import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Topology Filter NormedSpace

noncomputable section

namespace RenewableSelfRevision.Learning

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def response (L : A →L[ℝ] ℝ) (Q : A) (t : ℝ) := L (exp ℝ (t • Q))

def responseSlope (L : A →L[ℝ] ℝ) (Q R : A) (t : ℝ) :=
  deriv (fun h : ℝ => response L (Q+h • R) t) 0

theorem response_leading (L : A →L[ℝ] ℝ) (Q : A) :
    Tendsto (fun t => (response L Q t - L 1)/t) (𝓝[>] 0) (𝓝 (L Q)) := by
  have hh : HasDerivAt (response L Q) (L Q) 0 := by
    simpa [response, Function.comp_def] using
      L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const Q (0:ℝ))
  have h := hh.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  simpa [response, smul_eq_mul, div_eq_inv_mul] using h

theorem response_slope (L : A →L[ℝ] ℝ) (Q R : A) (t : ℝ) :
    HasDerivAt (fun h : ℝ => response L (Q+h • R) t)
      (t * L (fderiv ℝ (exp ℝ) (t • Q) R)) 0 := by
  have he : Differentiable ℝ (exp ℝ : A → A) :=
    fun x => (exp_analytic x).differentiableAt
  have hf : HasDerivAt (fun h : ℝ => t • (Q+h • R)) (t • R) 0 := by
    simpa only [one_smul, id_eq, Pi.smul_def] using (((hasDerivAt_id (0:ℝ)).smul_const R).const_add Q).const_smul t
  have ha := (he _).hasFDerivAt.comp_hasDerivAt 0 hf
  simpa [response, Function.comp_def, smul_eq_mul] using L.hasFDerivAt.comp_hasDerivAt 0 ha

theorem response_slope_leading (L : A →L[ℝ] ℝ) (Q R : A) :
    Tendsto (fun t => responseSlope L Q R t / t) (𝓝[>] 0) (𝓝 (L R)) := by
  have he : ContDiff ℝ 1 (exp ℝ : A → A) := contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  have hc : Continuous (fun t : ℝ => L (fderiv ℝ (exp ℝ) (t • Q) R)) :=
    L.continuous.comp (((he.continuous_fderiv le_rfl).comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const)
  have he0 := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).fderiv
  have hh : Tendsto (fun t : ℝ => L (fderiv ℝ (exp ℝ) (t • Q) R)) (𝓝[>] 0) (𝓝 (L R)) := by
    simpa [he0] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [responseSlope, (response_slope L Q R t).deriv,
    mul_div_cancel_left₀ _ (show 0 < t from ht).ne']

end RenewableSelfRevision.Learning

