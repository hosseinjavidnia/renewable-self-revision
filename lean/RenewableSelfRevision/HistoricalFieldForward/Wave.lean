import RenewableSelfRevision.HistoricalFieldForward.Flux

/-! Explicit scalar Fourier transform and right derivative for each
fixed-phase OU component, including the uptake drift. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Wave
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
variable (m : Mode) (c y ξ : ℝ)

def wave (ξ y : ℝ) : ℂ := Complex.exp (↑ξ * ↑y * Complex.I)
def offset (t : ℝ) := (exp (-m.a*t)-1)*(y+c/m.a)
def variance (t : ℝ) := m.σ^2 * (1-exp (-(2*m.a)*t)) / (2*m.a)
def symbol (t : ℝ) : ℂ :=
  ξ * (offset m c y t : ℂ) * Complex.I - (variance m t : ℂ)*ξ^2/2
def gen : ℂ := (ξ:ℂ) * ((-m.a*y-c:ℝ):ℂ) * Complex.I - (m.σ:ℂ)^2*ξ^2/2

theorem norm_wave : ‖wave ξ y‖ = 1 := by
  rw [wave,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

@[simp] theorem symbol_zero : symbol m c y ξ 0 = 0 := by simp [symbol,offset,variance]

set_option maxHeartbeats 600000 in
theorem derivative : HasDerivAt (symbol m c y ξ) (gen m c y ξ) 0 := by
  have ha := m.ha.ne'
  have he (k : ℝ) : HasDerivAt (fun t => exp (k*t)) k 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul k).exp
  have ho : HasDerivAt (offset m c y) (-m.a*y-c) 0 := by
    convert ((he (-m.a)).sub_const 1).mul_const (y+c/m.a) using 1
    field_simp
    ring
  have hv : HasDerivAt (variance m) (m.σ^2) 0 := by
    convert (((he (-(2*m.a))).const_sub 1).const_mul (m.σ^2)).div_const (2*m.a) using 1
    field_simp
  unfold symbol gen
  have hv' : HasDerivAt (fun t => (variance m t : ℂ)) ((m.σ:ℂ)^2) 0 :=
    by simpa only [Complex.ofReal_pow] using hv.ofReal_comp
  exact ((ho.ofReal_comp.const_mul (ξ:ℂ)).mul_const Complex.I).sub
    ((hv'.mul_const ((ξ:ℂ)^2)).div_const 2)

theorem scalar (t : ℝ≥0) :
    (∫ w, wave ξ (Noise.move m c w 0 t y) ∂Noise.BM) =
      wave ξ y * Complex.exp (symbol m c y ξ t) := by
  have he (w : Path) : wave ξ (Noise.move m c w 0 t y) =
      wave ξ (y+offset m c y t) * (wave ξ ∘ Noise.innovation m t) w := by
    simp only [wave,Function.comp_apply,← Complex.exp_add]
    rw [Noise.move_formula,sub_zero,Real.toNNReal_coe,Real.toNNReal_zero]
    unfold Noise.innovation Mode.c Noise.attenuation offset
    push_cast
    congr 1
    ring
  have hm : Continuous (wave ξ) := by unfold wave;fun_prop
  have hh : (∫ w, wave ξ w ∂gaussianReal 0 (m.var t)) =
      Complex.exp (-((variance m t:ℂ)*ξ^2/2)) := by
    have hu : variance m t = m.var t := by rw [m.var_eq,variance,neg_mul]
    rw [hu]
    simpa [charFun_apply_real,wave] using (charFun_gaussianReal (μ:=0) (v:=m.var t) ξ)
  simp_rw [he,integral_const_mul,(Noise.innovation_law m t).integral_comp
    hm.aestronglyMeasurable,hh]
  rw [wave,wave,← Complex.exp_add,← Complex.exp_add,symbol]
  push_cast
  congr 1
  ring

end Wave

end RenewableSelfRevision.HistoricalFieldForward
