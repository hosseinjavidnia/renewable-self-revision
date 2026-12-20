import RenewableSelfRevision.Reversal.Port
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace RenewableSelfRevision.Reversal.Opposed
open Real Filter Topology Perron Perron.Block Markov Markov.Law
open scoped Classical

variable {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (a : ℝ)

def flag (_ : Unit) (x : Bool) : ℝ := if x then 1 else -1
def q (x : Bool) := exp (a/2 * flag () x)/(2*cosh (a/2))

theorem positive (x : Bool) : 0 < q a x :=
  div_pos (exp_pos _) (mul_pos (by norm_num) (cosh_pos _))

theorem total : q a true + q a false = 1 := by
  simp only [q,flag,Bool.false_eq_true,if_false,if_true,mul_neg_one,mul_one,← add_div]
  rw [div_eq_one_iff_eq (by positivity),cosh_eq]
  ring

theorem difference : q a true - q a false = tanh (a/2) := by
  simp only [q,flag,Bool.false_eq_true,if_false,if_true,mul_neg_one,mul_one,← sub_div]
  rw [tanh_eq_sinh_div_cosh,sinh_eq]
  ring

theorem upper : tanh (a/2) ∈ Set.Ioo (-1:ℝ) 1 := by
  rw [← difference]
  exact ⟨by linarith [positive a true,total a],by linarith [positive a false,total a]⟩

def P : Block Unit Bool where
  dest _ _ := ()
  p _ x := r * q a x
  nn _ x := (mul_pos hr.1 (positive _ x)).le
  live _ := ⟨true,mul_pos hr.1 (positive _ _)⟩
  reach _ _ := .refl

theorem failure : (∑ x, (P hr a).p () x) + (1-r) = 1 ∧ 0 ≤ 1-r := by
  simp only [P,Fintype.sum_bool,←mul_add,total,mul_one]
  exact ⟨by ring,sub_nonneg.mpr hr.2⟩

theorem root : (P hr a).eigen.root = r := by
  have he := (P hr a).eigen.row ()
  rw [op_apply,Fintype.sum_bool] at he
  apply (mul_left_inj' ((P hr a).eigen.positive ()).ne').mp
  rw [← he]
  change r*q a true*(P hr a).eigen.v () + r*q a false*(P hr a).eigen.v () = _
  rw [← add_mul,← mul_add,total,mul_one]

theorem normalized (x : Bool) : (P hr a).eigen.law.p () x = q a x := by
  change r*q a x*(P hr a).eigen.v ()/((P hr a).eigen.root*(P hr a).eigen.v ()) = _
  have hp := hr.1
  have hv := (P hr a).eigen.positive ()
  rw [root]
  field_simp

theorem sign (x : Bool) : flag () (!x) = -flag () x := by
  cases x <;> norm_num [flag]

def reverse : Unit × Bool ≃ Unit × Bool where
  toFun p := ((),!p.2)
  invFun p := ((),!p.2)
  left_inv := by rintro ⟨_,x⟩; simp
  right_inv := by rintro ⟨_,x⟩; simp

def reciprocal : Reciprocal (P hr a) flag a where
  rev := reverse
  support i x := iff_of_true (mul_pos hr.1 (positive _ _)) (mul_pos hr.1 (positive _ _))
  origin _ _ _ := rfl
  target _ _ _ := rfl
  φ _ := 0
  odd _ x _ := sign x
  ratio i x _ := by
    change log (r*q a x/(r*q a (!x))) = a * flag () x + 0 - 0
    rw [add_zero,sub_zero,mul_div_mul_left _ _ hr.1.ne',q,q,sign,
      div_div_div_cancel_right₀ (by positivity),←exp_sub,log_exp]
    ring

end RenewableSelfRevision.Reversal.Opposed


namespace RenewableSelfRevision.Reversal.Opposed
open Real Filter Topology Perron Perron.Block Markov Markov.Law
open scoped Classical
variable {r θ : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (a : ℝ)

def work (θ a : ℝ) (i : Unit) (x : Bool) := θ*a*flag i x

theorem forcing (ht : 0 < θ) : Forcing (P hr) flag θ (work θ) where
  analytic i x := by
    have hu : AnalyticAt ℝ (fun a : ℝ => a/2) 0 :=
      analyticAt_id.div analyticAt_const (by norm_num)
    have hv : AnalyticAt ℝ (fun a : ℝ => cosh (a/2)) 0 :=
      analyticAt_cosh.comp' hu
    have hw : AnalyticAt ℝ (fun a : ℝ => exp (a/2 * flag () x)) 0 :=
      (hu.mul analyticAt_const).rexp'
    exact analyticAt_const.mul (hw.div (analyticAt_const.mul hv) (by positivity))
  same := Eventually.of_forall fun _ => ⟨rfl,fun _ _ =>
    iff_of_true (mul_pos hr.1 (positive _ _)) (mul_pos hr.1 (positive _ _))⟩
  reciprocal := Eventually.of_forall fun a => ⟨reciprocal hr a⟩
  positive := ht
  gauge := Eventually.of_forall fun a => ⟨0,fun _ _ _ => by simp [work]⟩

theorem mean : current (P hr) flag () a = tanh (a/2) := by
  have hh : (P hr a).eigen.law.row flag = fun _ => tanh (a/2) := by
    funext i
    cases i
    simp [row,normalized,flag,← difference,sub_eq_add_neg]
  rw [current,localMean,hh,mean_constant]

theorem spread : variance (P hr) flag () a = 1/cosh (a/2)^2 := by
  let Q := (P hr a).eigen.law
  have hc : Sensitivity.mean flag () Q = tanh (a/2) := mean hr a
  have hi (x : Bool) : Sensitivity.innovation flag () Q () x = flag () x - tanh (a/2) := by
    rw [Sensitivity.innovation,hc,show Q.dest () x = () from rfl,add_sub_cancel_right]
  have hv : 1 - tanh (a/2)^2 = 1/cosh (a/2)^2 := by
    have hp := cosh_pos (a/2)
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    linarith [cosh_sq_sub_sinh_sq (a/2)]
  have he : Q.row (fun i x =>
      Sensitivity.innovation flag () Q i x * Sensitivity.innovation flag () Q i x) =
      fun _ => 1/cosh (a/2)^2 := by
    funext i
    cases i
    have hq : Q.p () = q a := funext (normalized hr a)
    simp only [row,Fintype.sum_bool,hi,hq,flag,if_true,Bool.false_eq_true,if_false,smul_eq_mul,← hv]
    linarith [congrArg (fun y => y * (1+tanh (a/2)^2)) (total a),
      congrArg (fun y => y * tanh (a/2)) (difference a)]
  exact (congrArg (Q.mean ()) he).trans (Q.mean_constant () _)

theorem measured :
    feed (P hr) (work θ) () a = θ*a*tanh (a/2) ∧
    noise (P hr) (work θ) () a = (θ*a)^2 / cosh (a/2)^2 := by
  have he := Reversal.measured (M := P hr a) (J := flag) (W := work θ a)
    () (θ*a) 0 0 (fun _ _ _ => by simp [work])
  change feed (P hr) (work θ) () a = θ*a*current (P hr) flag () a + 0 ∧
    noise (P hr) (work θ) () a = (θ*a)^2 * variance (P hr) flag () a at he
  rw [mean,spread,add_zero,← mul_div_assoc,mul_one] at he
  exact he

end RenewableSelfRevision.Reversal.Opposed
