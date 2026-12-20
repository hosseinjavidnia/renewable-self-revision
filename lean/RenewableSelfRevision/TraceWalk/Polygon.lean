import RenewableSelfRevision.TraceWalk.Driver
import RenewableSelfRevision.Wiener.Reflection

/-! Each trajectory is tracked by a continuous interpolation. Every cell
step, including a rejected transfer, is represented exactly at its grid time. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov Markov.Law Filter Topology
variable (hv : ∀ i, 0 < v i) (T : ℝ) (w : List (Step ι))

def polygon := Wiener.project (readout ι) T
  ((chain v hv).scaledPath (increment v) () T (scale v B) w)

def lengthBound := ∑ a, ‖increment v () a‖

def error (v : ι → ℝ) (B : ℝ) := ‖readout ι‖ * ((scale v B)⁻¹ * lengthBound v)

theorem lengthBound_nn : 0 ≤ lengthBound v := Finset.sum_nonneg fun _ _ => norm_nonneg _

include hv in
theorem scale_tendsto : Tendsto (scale v) atTop atTop :=
  tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr (clock_pos v hv))

include hv in
theorem error_tendsto : Tendsto (error v) atTop (𝓝 0) := by
  simpa only [zero_mul,mul_zero] using
    (((scale_tendsto v hv).inv_tendsto_atTop).mul_const (lengthBound v)).const_mul ‖readout ι‖

include hv in
theorem error_nn {B : ℝ} (hb : 0 < B) : 0 ≤ error v B :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (scale_pos v hv hb).le) (lengthBound_nn v))

theorem tracked {B : ℝ} (hb : 0 < B) (t : Time T) (i : ι) :
    |polygon v B hv T w t i - net B (w.take (horizon t.val (scale v B))) i| ≤ error v B := by
  let c := scale v B
  let Q := chain v hv
  let u := c^2 * t.val
  let a := (c⁻¹ • Q.line (increment v) () w u)
  let b := c⁻¹ • Q.partialSum (increment v) () w ⌊u⌋₊
  have he : ‖a - b‖ ≤ c⁻¹ * lengthBound v := by
    have hu : 0 ≤ u := mul_nonneg (sq_nonneg _) t.property.1
    unfold a b
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (scale_pos v hv hb))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (scale_pos v hv hb).le)
    exact Q.line_floor (fun _ x => Finset.single_le_sum (f:=fun a => ‖increment v () a‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) (lengthBound_nn v) _ _ hu
  have hh := ((readout ι).le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [map_sub] at hh
  have ht := (norm_le_pi_norm ((readout ι) a - (readout ι) b) i).trans hh
  rw [Real.norm_eq_abs,Pi.sub_apply] at ht
  rw [← read_net v B hv]
  exact ht

theorem node {B : ℝ} (hb : 0 < B) (k : ℕ) {t : Time T}
    (ht : t.val = k / (scale v B)^2) :
    polygon v B hv T w t = net B (w.take k) := by
  have he : (scale v B)^2*t.val = k := by
    rw [ht,mul_div_cancel₀ _ (pow_ne_zero _ (scale_pos v hv hb).ne')]
  simp only [polygon,Wiener.project,scaledPath,ContinuousMap.coe_mk,he,line_at_nat,partialSum]
  exact read_net v B hv _

end RenewableSelfRevision.TraceWalk
