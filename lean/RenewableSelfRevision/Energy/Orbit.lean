import RenewableSelfRevision.Energy.Weak
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A contraction semigroup acting in the positive direction of a single
coordinate. The extension to negative time is used only for continuity. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure Orbit (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  S : ℝ → H →L[ℝ] H
  zero : ∀ x, S 0 x = x
  add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S s (S t x) = S (s+t) x
  contract : ∀ t x, ‖S t x‖ ≤ ‖x‖
  cont : ∀ x, Continuous fun t => S t x

namespace Orbit
variable (U : Orbit H) {t h : ℝ}

def prim (t : ℝ) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ∫ s in (0:ℝ)..t, U.S s x
       map_add' := by
         intro x y
         simp only [map_add]
         exact intervalIntegral.integral_add ((U.cont x).intervalIntegrable ..)
           ((U.cont y).intervalIntegrable ..)
       map_smul' := by
         intro r x
         simp only [map_smul,RingHom.id_apply]
         exact intervalIntegral.integral_smul r _ } : H →ₗ[ℝ] H)
    |t| (fun x => by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=0) (b:=t) (f:=fun s => U.S s x) (fun s _ => U.contract s x)
      rw [sub_zero,mul_comm] at hh
      exact hh)

def avg (h : ℝ) := h⁻¹ • U.prim h

omit [CompleteSpace H] in
def slope (h : ℝ) := h⁻¹ • (U.S h - ContinuousLinearMap.id ℝ H)

omit [CompleteSpace H] in
theorem prim_bound (t : ℝ) (x : H) : ‖U.prim t x‖ ≤ |t| * ‖x‖ := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (f:=fun s => U.S s x) (fun s _ => U.contract s x)
  rw [sub_zero,mul_comm] at hh
  exact hh

omit [CompleteSpace H] in
theorem avg_bound (h : ℝ) (x : H) : ‖U.avg h x‖ ≤ ‖x‖ := by
  by_cases hh : h = 0
  · simp [avg,hh]
  rw [avg,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv]
  exact (inv_mul_le_iff₀ (abs_pos.mpr hh)).mpr (U.prim_bound h x)

theorem avg_limit (x : H) : Tendsto (fun h => U.avg h x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have ht := intervalIntegral.integral_hasDerivAt_right
    ((U.cont x).intervalIntegrable 0 0) ((U.cont x).stronglyMeasurableAtFilter _ _)
    (U.cont x).continuousAt
  have he := ht.tendsto_slope_zero_right
  simp only [zero_add,intervalIntegral.integral_same,sub_zero,U.zero] at he
  exact he

omit [CompleteSpace H] in
theorem prim_diff (ht : 0 ≤ t) (hh : 0 ≤ h) (x : H) :
    U.prim t (U.S h x - x) = U.prim h (U.S t x - x) := by
  have id (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      U.prim a (U.S b x) = U.prim (a+b) x - U.prim b x := by
    change (∫ s in (0:ℝ)..a, U.S s (U.S b x)) =
      (∫ s in (0:ℝ)..a+b, U.S s x) - ∫ s in (0:ℝ)..b, U.S s x
    rw [intervalIntegral.integral_interval_sub_left
      ((U.cont x).intervalIntegrable ..) ((U.cont x).intervalIntegrable ..)]
    refine Eq.trans (b:=∫ s in (0:ℝ)..a, U.S (s+b) x) ?_ ?_
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha]
      exact fun _ hs => U.add _ _ hs.1 hb _
    · simpa only [zero_add] using intervalIntegral.integral_comp_add_right
        (a:=0) (b:=a) (fun s => U.S s x) b
  rw [map_sub,map_sub,id t h ht hh,id h t hh ht,add_comm t h]
  abel

omit [CompleteSpace H] in
theorem slope_primitive (ht : 0 ≤ t) (hh : 0 ≤ h) (x : H) :
    U.prim t (U.slope h x) = U.avg h (U.S t x-x) := by
  simp only [slope,avg,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,map_smul,U.prim_diff ht hh]

end Orbit
end RenewableSelfRevision.Energy
