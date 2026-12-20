import RenewableSelfRevision.Response.Duo
import RenewableSelfRevision.Response.Transaction

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning
open scoped RealInnerProductSpace
abbrev Plane := EuclideanSpace ℝ Bool

def diagonal (a : ℝ) : Plane := WithLp.toLp 2 (fun _ => a)

def shared : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => diagonal ((x true+x false)/2)
    map_add' := by intro x y;ext i;simp [diagonal];ring
    map_smul' := by intro r x;ext i;simp [diagonal];ring }

theorem shared_apply (x : Plane) (i : Bool) : shared x i = (x true+x false)/2 := rfl

theorem shared_projector : Projector shared := by
  constructor
  · intro x
    ext i
    simp only [shared_apply]
    ring
  intro x y
  simp [PiLp.inner_apply,shared_apply]
  ring

theorem shared_range (x : Plane) :
    shared x = x ↔ x true=x false := by
  constructor
  · intro h
    conv_lhs => rw [← h]
    conv_rhs => rw [← h]
    rfl
  intro h
  ext i
  cases i <;> simp only [shared_apply,h] <;> ring

def responsePair (i : Bool) (x : Plane) :=
  payoff basePair (flow (cells (1+x false) (1+x true)) 1) (readPair i)

theorem repair_dwell (i : Bool) (x : Plane) :
    responsePair i x = 1-exp (-(1+x i)) := by
  simpa [responsePair,coupon] using
    pair_payoff (fun j => 1+x j) (t:=1) zero_le_one i

def dualLoss (x : Plane) := -(responsePair false x + responsePair true x)
def guardValue (x : Plane) := responsePair false x-responsePair true x
def baseSlope := exp (-1)
def dualGrad := diagonal (-baseSlope)
def activeStep (α : ℝ) := (-α) • dualGrad

theorem derivative_cell (i : Bool) (x : Plane) :
    HasFDerivAt (responsePair i) (exp (-(1+x i)) • EuclideanSpace.proj (𝕜:=ℝ) i) x := by
  have hh := ((((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt (x:=x)).const_add 1).neg.exp).const_sub 1
  simp only [funext (repair_dwell i)]
  convert hh using 1
  simp

theorem loss_gradient : HasGradientAt dualLoss dualGrad 0 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hh := ((derivative_cell false 0).add (derivative_cell true 0)).neg
  convert hh using 1
  ext d
  change ⟪dualGrad,d⟫ = _
  simp [dualGrad,diagonal,PiLp.inner_apply,baseSlope]
  ring

theorem guard_gradient :
    HasFDerivAt guardValue (baseSlope •
      (EuclideanSpace.proj (𝕜:=ℝ) false - EuclideanSpace.proj (𝕜:=ℝ) true)) 0 := by
  simpa [guardValue,baseSlope,smul_sub] using
    (derivative_cell false 0).fun_sub (derivative_cell true 0)

theorem compatible_iff (d : Plane) :
    fderiv ℝ guardValue 0 d = 0 ↔ shared d = d := by
  rw [guard_gradient.fderiv,shared_range]
  simp [baseSlope,(exp_pos _).ne,sub_eq_zero,eq_comm]

theorem step_apply (α : ℝ) (i : Bool) : activeStep α i = α*baseSlope := by
  simp [activeStep,dualGrad,diagonal]

theorem step_norm (α : ℝ) : ‖activeStep α‖^2 = 2*(α*baseSlope)^2 := by
  simp [EuclideanSpace.norm_sq_eq,step_apply,mul_pow,sq_abs]

theorem guard_exact (α : ℝ) : guardValue (activeStep α) = guardValue 0 := by
  simp [guardValue,repair_dwell,step_apply]




theorem slope_pos : 0 < baseSlope := exp_pos _
theorem slope_lt : baseSlope < 1 := exp_lt_one_iff.mpr (by norm_num)

variable {α : ℝ}

theorem cell_segment (i : Bool) (hα : 0 < α) :
    FixedSlope (responsePair i) 0 (activeStep α) (baseSlope*(α*baseSlope)) 1 := by
  let y := α*baseSlope
  have hy : 0 < y := mul_pos hα slope_pos
  refine ⟨fun s => exp (-(1+s*y))*y,fun t ht => ⟨?_,?_⟩⟩
  · have hd : HasDerivAt (fun s : ℝ => (0:Plane)+s • activeStep α) (activeStep α) t := by
      simpa using (hasDerivAt_id' t).smul_const (activeStep α)
    simpa [step_apply,y] using
      (derivative_cell i _).comp_hasDerivAt (f:=fun s => 0+s • activeStep α) t hd
  dsimp only
  rw [step_norm,show -(1+t*y) = -1+ -(t*y) by ring,exp_add]
  have hty := mul_nonneg ht.1 hy.le
  have hh : exp (-(t*y)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ baseSlope*y := mul_nonneg slope_pos.le hy.le
  have he := mul_le_mul_of_nonneg_right hh hc
  have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (-(t*y))) hc
  change |baseSlope*exp (-(t*y))*y-baseSlope*y| ≤ 1*(2*y^2)*t
  have hv := mul_le_mul_of_nonneg_right slope_lt.le (mul_nonneg (sq_nonneg y) ht.1)
  have hw := mul_nonneg (sq_nonneg y) ht.1
  apply abs_le.mpr
  constructor <;> linarith

theorem dual_control (hα : 0 < α) :
    lossControl dualLoss 0 dualGrad 2 (activeStep α) := by
  have hh : ⟪dualGrad,activeStep α⟫ = -2*(baseSlope*(α*baseSlope)) := by
    simp [PiLp.inner_apply,dualGrad,diagonal,step_apply]
    ring
  unfold lossControl dualLoss
  rw [hh]
  have hu := abs_le.mp (cell_segment false hα).value
  have hv := abs_le.mp (cell_segment true hα).value
  apply abs_le.mpr
  constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem gains (hα : 0 < α) (h : α ≤ 1/4) :
    let b := baseSlope*(α*baseSlope)-‖activeStep α‖^2/2
    0 < b ∧ ∀ i, b ≤ responsePair i (activeStep α)-responsePair i 0 := by
  dsimp only
  constructor
  · rw [step_norm,show baseSlope*(α*baseSlope)-2*(α*baseSlope)^2/2 =
      α*baseSlope^2*(1-α) by ring]
    exact mul_pos (mul_pos hα (sq_pos_of_pos slope_pos)) (by linarith)
  intro i
  have hh := (abs_le.mp (cell_segment i hα).value).1
  rw [zero_add] at hh
  linarith



theorem compatible (hα : 0 < α) (h : α ≤ 1/4) (C b₁ b₂ : ℝ)
    (hc : 0 ≤ C) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) :
    let d := activeStep α
    let J := baseSlope • ContinuousLinearMap.id ℝ Plane
    let A := ContinuousLinearMap.id ℝ Plane
    let γ := baseSlope*(α*baseSlope)
    let W := C+b₁+b₂+1
    0 < W ∧ 0 < W-C-b₁-b₂ ∧ C < W ∧
    HasGradientAt dualLoss dualGrad 0 ∧ Projector shared ∧ shared d = d ∧ d ≠ 0 ∧
    guardValue d = guardValue 0 ∧
    (∀ i, |d i| < 1/2 ∧ J d i = γ ∧ FixedSlope (responsePair i) 0 d (J d i) 1) ∧
    0 < γ-‖d‖^2/2 ∧ (∀ i, γ-‖d‖^2/2 ≤ responsePair i d-responsePair i 0) ∧
    0 < dualLoss 0-dualLoss d ∧
    fraction A shared dualGrad/3 ≤
      (dualLoss 0-dualLoss (shared d))/(dualLoss 0-dualLoss d) := by
  dsimp only
  have hh : shared (activeStep α) = activeStep α :=
    (shared_range _).mpr (by simp only [step_apply])
  have hy := mul_pos hα slope_pos
  have hd : activeStep α ≠ 0 := by
    intro he
    have hu := step_apply α true
    rw [he] at hu
    exact hy.ne hu
  have hg := gains hα h
  have hp : shared dualGrad ≠ 0 := by
    intro he
    apply hd
    rw [← hh,activeStep,map_smul,he,smul_zero]
  have hw : 0 < dualLoss 0 - dualLoss (activeStep α) := by
    unfold dualLoss
    linarith [hg.1,hg.2 false,hg.2 true]
  have hA : Projector (ContinuousLinearMap.id ℝ Plane) := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have hl : α*2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu := dual_control hα
  have ht := persistent_gain hA shared_projector (fun _ => rfl)
    (x:=0) (f:=dualLoss) hα hl (right_mem_Icc.mpr zero_le_one) le_rfl
      (by simpa [activeStep] using hw) hp hu (by simpa only [one_smul,
        ContinuousLinearMap.id_apply,← show activeStep α = (-α) • dualGrad from rfl,hh])
  refine ⟨by linarith,by linarith,by linarith,loss_gradient,shared_projector,hh,hd,guard_exact α,
    ?_,hg.1,hg.2,hw,?_⟩
  · intro i
    have hq : (baseSlope • ContinuousLinearMap.id ℝ Plane) (activeStep α) i =
        baseSlope*(α*baseSlope) := by simp [step_apply]
    rw [hq]
    exact ⟨by rw [step_apply,abs_of_pos hy]; nlinarith [slope_lt],
      rfl,cell_segment i hα⟩
  simpa only [one_mul,one_smul,zero_add,ContinuousLinearMap.id_apply,activeStep]
    using ht.2.1.trans ht.1


end RenewableSelfRevision.Response

