import RenewableSelfRevision.Nonlinear.Path

/-! Compact paths extended constantly at each end for integration.
The driver is centered at its own origin before reflection. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real intervalIntegral
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ}
  (b : (κ → ℝ) → (κ → ℝ)) (x : κ → ℝ) (w y : Path κ T)

def extend : C(ℝ,κ → ℝ) :=
  if h : 0 ≤ T then ⟨fun s => w (projIcc 0 T h s),w.continuous.comp continuous_projIcc⟩
  else 0

omit [Fintype κ] in
theorem extend_mem (s : ℝ) (hs : s ∈ Icc 0 T) : extend w s = w ⟨s,hs⟩ := by
  rw [extend,dif_pos (hs.1.trans hs.2)]
  exact congrArg w (projIcc_of_mem _ hs)

omit [Fintype κ] in
theorem extend_time (t : Time T) : extend w t.val = w t := extend_mem w _ t.property

def center : Path κ T := w - ContinuousMap.const (Time T) (extend w 0)

omit [Fintype κ] in
theorem center_apply (t : Time T) : center w t = w t - extend w 0 := rfl

theorem center_dist (v : Path κ T) : dist (center w) (center v) ≤ 2*dist w v := by
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_
  have h := t.property.1.trans t.property.2
  rw [center_apply,center_apply,extend_mem w 0 ⟨le_rfl,h⟩,extend_mem v 0 ⟨le_rfl,h⟩,two_mul]
  exact (dist_sub_sub_le ..).trans (add_le_add (ContinuousMap.dist_apply_le_dist _)
    (ContinuousMap.dist_apply_le_dist _))

def primitive (f : C(ℝ,κ → ℝ)) : Path κ T :=
  ⟨fun t => ∫ s in (0:ℝ)..t.val, f s,
    (continuous_primitive (f.continuous.intervalIntegrable (μ:=MeasureTheory.volume)) 0).comp
      continuous_subtype_val⟩

def integ : Path κ T :=
  if h : Continuous b then primitive ⟨fun t => b (extend y t),h.comp (extend y).continuous⟩
  else 0

theorem integ_apply (hb : Continuous b) (t : Time T) :
    integ b y t = ∫ s in (0:ℝ)..t.val, b (extend y s) := by
  rw [integ,dif_pos hb]
  rfl

def picard : Path κ T := reflect x (center w + integ b y)

def Solves (z : Path κ T) := picard b x w z = z

def stretch (r : ℝ) : Path κ T :=
  ⟨fun t => Real.exp (r*t.val) • y t,by fun_prop⟩

omit [Fintype κ] in
theorem stretch_apply (r : ℝ) (t : Time T) : stretch y r t = Real.exp (r*t.val) • y t := rfl

omit [Fintype κ] in
theorem stretch_neg (r : ℝ) : stretch (stretch y r) (-r) = y := by
  apply ContinuousMap.ext
  intro t
  rw [stretch_apply,stretch_apply,smul_smul,← Real.exp_add,neg_mul,neg_add_cancel,exp_zero,one_smul]

omit [Fintype κ] in
theorem stretch_cancel (r : ℝ) : stretch (stretch y (-r)) r = y := by
  simpa only [neg_neg] using stretch_neg y (-r)

theorem stretch_point (v : Path κ T) (r : ℝ) (t : Time T) :
    dist (stretch y r t) (stretch v r t) = exp (r*t.val)*dist (y t) (v t) := by
  rw [stretch_apply,stretch_apply,dist_smul₀,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

theorem stretch_dist (v : Path κ T) {r : ℝ} (hr : 0 ≤ r) :
    dist (stretch y r) (stretch v r) ≤ exp (r*T)*dist y v := by
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_
  rw [stretch_point]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hr))
    (ContinuousMap.dist_apply_le_dist _) dist_nonneg (Real.exp_pos _).le

theorem shrink_dist (v : Path κ T) {r : ℝ} (hr : 0 ≤ r) :
    dist (stretch y (-r)) (stretch v (-r)) ≤ dist y v := by
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun t => ?_
  rw [stretch_point]
  have h : exp (-r*t.val) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) t.property.1)
  exact (mul_le_of_le_one_left dist_nonneg h).trans (ContinuousMap.dist_apply_le_dist _)

theorem picard_dist (z : κ → ℝ) (v : Path κ T) :
    dist (picard b x w y) (picard b z v y) ≤ dist x z + 4*dist w v := by
  have he := reflect_bound x (center w+integ b y) z (center v+integ b y)
  rw [dist_add_right] at he
  unfold picard
  linarith [center_dist w v]

end RenewableSelfRevision.Nonlinear
