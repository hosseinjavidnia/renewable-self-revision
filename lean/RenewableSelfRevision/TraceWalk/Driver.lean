import RenewableSelfRevision.TraceWalk.Word
import RenewableSelfRevision.Markov.Invariance
import RenewableSelfRevision.Markov.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Scale capacity and increments by the same clock factor. This changes
the limiting duration and keeps the original walk mesh. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov Markov.Law

abbrev Space (ι : Type*) := EuclideanSpace ℝ ι

def readout (ι : Type*) [Fintype ι] : Space ι →L[ℝ] (ι → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.toContinuousLinearMap

def scale (v : ι → ℝ) (B : ℝ) := Real.sqrt (clock v) * B

def increment (v : ι → ℝ) (_ : Unit) (a : Step ι) : Space ι :=
  WithLp.toLp 2 (Real.sqrt (clock v) • attempted 1 a)

def rate : (ι → ℝ) →L[ℝ] ℝ := ∑ i, (m i/v i) • ContinuousLinearMap.proj i

abbrev price := (rate v m).comp (readout ι)

theorem rate_apply (x : ι → ℝ) : rate v m x = ∑ i, (m i/v i) * x i := by
  simp [rate,ContinuousLinearMap.sum_apply]

theorem rate_unit (j : ι) : rate v m (Pi.single j 1) = m j / v j := by
  simp [rate_apply,Pi.single_apply]

theorem read_increment (a : Step ι) :
    readout ι (increment v () a) = Real.sqrt (clock v) • attempted 1 a := rfl

variable (hv : ∀ i, 0 < v i)
include hv

theorem scale_pos {B : ℝ} (hb : 0 < B) : 0 < scale v B :=
  mul_pos (Real.sqrt_pos.mpr (clock_pos v hv)) hb

theorem scale_horizon (T : ℝ) :
    horizon (T / clock v) (scale v B) = horizon T B := by
  have hc := clock_pos v hv
  rw [horizon,horizon,scale,mul_pow,Real.sq_sqrt hc.le]
  congr 1
  field_simp

theorem centered : ∀ u, (chain v hv).row (increment v) u = 0 := by
  intro u
  rw [row,sum_step]
  simp only [chain,increment,attempted,prob,smul_zero,smul_neg]
  simp

abbrev walk := (chain v hv).driver () (increment v)
abbrev noise := (readout ι).comp (walk v hv)

theorem step_read (a : Step ι) :
    readout ι ((scale v B)⁻¹ • increment v () a) = attempted B a := by
  have hc := (Real.sqrt_pos.mpr (clock_pos v hv)).ne'
  rw [map_smul,read_increment,smul_smul,scale,mul_inv, mul_right_comm,inv_mul_cancel₀ hc,one_mul]
  rcases a with _|⟨j,_|_⟩ <;> ext i <;> simp [attempted,Pi.single_apply]

omit hv in
theorem rate_step (a : Step ι) :
    Real.exp (rate v m (attempted B a)) = tilt v m B a := by
  rcases a with _|⟨j,_|_⟩ <;> simp [attempted,tilt,rate_apply,Pi.single_apply]

theorem read_net (w : List (Step ι)) :
    readout ι ((scale v B)⁻¹ • (chain v hv).accumulated (increment v) () w) = net B w := by
  induction w with
  | nil => simp [net,accumulated]
  | cons a w ih =>
    rw [accumulated,smul_add,map_add,step_read v B hv]
    exact congrArg (attempted B a + ·) ih

omit hv in
theorem multiplier_eq (w : List (Step ι)) :
    multiplier v m B w = Real.exp (rate v m (net B w)) := by
  induction w with
  | nil => simp [multiplier,net]
  | cons a w ih =>
    change tilt v m B a * multiplier v m B w = Real.exp (rate v m (attempted B a + net B w))
    rw [map_add,Real.exp_add,rate_step,ih]

theorem terminal_eq {T : ℝ} (ht : 0 ≤ T) {w : List (Step ι)}
    (hw : w.length = horizon T (scale v B)) :
    Real.exp (price v m ((chain v hv).scaledPath (increment v) () T (scale v B) w
      ⟨T,ht,le_refl T⟩)) = multiplier v m B w := by
  rw [price,ContinuousLinearMap.comp_apply,full_endpoint _ _ _ ht _ hw,
    read_net v B hv,multiplier_eq v m B]

end RenewableSelfRevision.TraceWalk
