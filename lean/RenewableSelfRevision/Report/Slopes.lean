import RenewableSelfRevision.Response.Bias
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Response

def affineThird {f g : ℝ → ℝ} {M N h : ℝ} (F : Third f h M) (G : Third g h N)
    (a b c : ℝ) : Third (fun x => a*f x + b*g x + c) h (|a| *M+|b| *N) where
  d x := a*F.d x + b*G.d x
  e x := a*F.e x + b*G.e x
  u x := a*F.u x + b*G.u x
  first x hx := (((F.first x hx).const_mul a).fun_add ((G.first x hx).const_mul b)).add_const c
  second x hx := ((F.second x hx).const_mul a).fun_add ((G.second x hx).const_mul b)
  third x hx := ((F.third x hx).const_mul a).fun_add ((G.third x hx).const_mul b)
  bound x hx := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (F.bound x hx) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (G.bound x hx) (abs_nonneg _))

def constantThird (c h : ℝ) : Third (fun _ => c) h 0 where
  d _ := 0
  e _ := 0
  u _ := 0
  first x _ := hasDerivAt_const _ _
  second x _ := hasDerivAt_const _ _
  third x _ := hasDerivAt_const _ _
  bound _ _ := by simp

theorem cube_product {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) hy

def logistic (b r x : ℝ) := (1+exp (-(b+r*x)))⁻¹

theorem logistic_range (b r x : ℝ) : 0 ≤ logistic b r x ∧ logistic b r x ≤ 1 := by
  unfold logistic
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [exp_pos (-(b+r*x))])⟩

theorem logistic_d (b r x : ℝ) :
    HasDerivAt (logistic b r) (r*logistic b r x*(1-logistic b r x)) x := by
  have he := (((hasDerivAt_id' x).const_mul r).const_add b).neg.exp
  have hp : 0 < 1+exp (-(b+r*x)) := by positivity
  convert (he.const_add 1).inv hp.ne' using 1
  unfold logistic
  simp only [Pi.neg_apply]
  field_simp
  ring

def logisticThird (b r h : ℝ) (hl : |r| ≤ 3) : Third (logistic b r) h 27 where
  d x := r*logistic b r x*(1-logistic b r x)
  e x := r^2*logistic b r x*(1-logistic b r x)*(1-2*logistic b r x)
  u x := r^3*(logistic b r x*(1-logistic b r x))*(1-6*(logistic b r x*(1-logistic b r x)))
  first x _ := logistic_d b r x
  second x _ := by
    have hg := logistic_d b r x
    convert (hg.const_mul r).mul (hg.const_sub 1) using 1
    ring
  third x _ := by
    have hg := logistic_d b r x
    convert ((hg.const_mul (r^2)).mul (hg.const_sub 1)).mul
      ((hg.const_mul 2).const_sub 1) using 1
    simp only [Pi.mul_apply]
    ring
  bound x _ := by
    obtain ⟨h₁,h₂⟩ := logistic_range b r x
    set u := logistic b r x
    have hh : 0 ≤ u*(1-u) := mul_nonneg h₁ (by linarith)
    have ht : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
    rw [mul_assoc,abs_mul,abs_pow]
    have hn : |r|^3 ≤ 3^3 := pow_le_pow_left₀ (abs_nonneg _) hl 3
    have hb := cube_product (x:=u*(1-u)) (y:=1-6*(u*(1-u)))
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact (mul_le_of_le_one_right (by positivity) hb).trans (hn.trans (by norm_num))

def decay (r x : ℝ) := r * exp (-x)

theorem decay_d (r x : ℝ) : HasDerivAt (decay r) (-decay r x) x := by
  convert (hasDerivAt_id' x).neg.exp.const_mul r using 1
  simp [decay]

def survival (r x : ℝ) := exp (-decay r x)

theorem survival_d (r x : ℝ) :
    HasDerivAt (survival r) (decay r x * survival r x) x := by
  convert (decay_d r x).neg.exp using 1
  simp [survival,mul_comm]

def survivalThird (r h : ℝ) (hr : 0 ≤ r) (hh : decay r (-h) ≤ 1) :
    Third (survival r) h 5 where
  d x := decay r x * survival r x
  e x := (decay r x ^ 2-decay r x)*survival r x
  u x := (decay r x ^ 3-3*decay r x ^ 2+decay r x)*survival r x
  first x _ := survival_d r x
  second x _ := by
    convert (decay_d r x).mul (survival_d r x) using 1
    ring
  third x _ := by
    have hg := decay_d r x
    convert ((hg.pow 2).fun_sub hg).mul (survival_d r x) using 1
    norm_num
    ring
  bound x hx := by
    have h₀ : 0 ≤ decay r x := by unfold decay; positivity
    have h₁ : decay r x ≤ 1 := (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg hx.1)) hr).trans hh
    have he : |survival r x| ≤ 1 := by
      rw [survival,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by linarith)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) he).trans ?_
    have h₂ : decay r x ^ 2 ≤ 1 := pow_le_one₀ h₀ h₁
    have h₃ : decay r x ^ 3 ≤ 1 := pow_le_one₀ h₀ h₁
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (decay r x),pow_nonneg h₀ 3]


def flippedThird {f : ℝ → ℝ} {M h : ℝ} (F : Third f h M) :
    Third (fun x => f (-x)) h M where
  d x := -F.d (-x)
  e x := F.e (-x)
  u x := -F.u (-x)
  first x hx := swap_deriv (F.first (-x) ⟨neg_le_neg hx.2,by linarith [hx.1]⟩)
  second x hx := by
    have hh := (swap_deriv (F.second (-x) ⟨neg_le_neg hx.2,by linarith [hx.1]⟩)).neg
    rw [neg_neg] at hh
    exact hh
  third x hx := swap_deriv (F.third (-x) ⟨neg_le_neg hx.2,by linarith [hx.1]⟩)
  bound x hx := by
    rw [abs_neg]
    exact F.bound (-x) ⟨neg_le_neg hx.2,by linarith [hx.1]⟩

def waiting (k t x : ℝ) := exp (-((k+x+1)*t))
def invRate (k x : ℝ) := (k+x+1)⁻¹
def safeRace (k t x : ℝ) := 1-invRate k x*(1-waiting k t x)

theorem wait_d (k t x : ℝ) :
    HasDerivAt (waiting k t) (-t*waiting k t x) x := by
  convert ((((hasDerivAt_id' x).const_add k).add_const 1).mul_const t).neg.exp using 1
  simp [waiting,mul_comm]

theorem inv_d (k x : ℝ) (hp : 0 < k+x+1) :
    HasDerivAt (invRate k) (-(invRate k x)^2) x := by
  convert (((hasDerivAt_id' x).const_add k).add_const 1).inv hp.ne' using 1
  simp [invRate,div_eq_mul_inv]

def waitThird {k t h : ℝ} (hk : 3 ≤ k-h+1) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    Third (waiting k t) h 8 where
  d x := -t*waiting k t x
  e x := t^2*waiting k t x
  u x := -t^3*waiting k t x
  first x _ := wait_d k t x
  second x _ := by convert (wait_d k t x).const_mul (-t) using 1;ring
  third x _ := by convert (wait_d k t x).const_mul (t^2) using 1;ring
  bound x hx := by
    have hh : 0 ≤ k+x+1 := by linarith [hx.1]
    have hi : waiting k t x ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh ht))
    rw [abs_mul, abs_neg, abs_of_nonneg (pow_nonneg ht _), abs_of_pos (show 0 < waiting k t x from exp_pos _)]
    exact (mul_le_of_le_one_right (pow_nonneg ht _) hi).trans
      ((pow_le_pow_left₀ ht ht' 3).trans (by norm_num))

def safeThird {k t h : ℝ} (hk : 3 ≤ k-h+1) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    Third (safeRace k t) h 5 where
  d x := (invRate k x)^2*(1-waiting k t x)-invRate k x*t*waiting k t x
  e x := -2*(invRate k x)^3*(1-waiting k t x)+2*(invRate k x)^2*t*waiting k t x+
    invRate k x*t^2*waiting k t x
  u x := 6*(invRate k x)^4*(1-waiting k t x)-6*(invRate k x)^3*t*waiting k t x-
    3*(invRate k x)^2*t^2*waiting k t x-invRate k x*t^3*waiting k t x
  first x hx := by
    have hw := inv_d k x (by linarith [hx.1])
    convert (hw.mul ((wait_d k t x).const_sub 1)).const_sub 1 using 1
    ring
  second x hx := by
    have hw := inv_d k x (by linarith [hx.1])
    have hz := wait_d k t x
    convert ((hw.pow 2).mul (hz.const_sub 1)).fun_sub ((hw.mul_const t).mul hz) using 1
    norm_num
    ring
  third x hx := by
    have hw := inv_d k x (by linarith [hx.1])
    have hz := wait_d k t x
    convert ((((hw.pow 3).const_mul (-2)).mul (hz.const_sub 1)).fun_add
      ((((hw.pow 2).const_mul 2).mul_const t).mul hz)).fun_add ((hw.mul_const (t^2)).mul hz) using 1
    norm_num
    ring
  bound x hx := by
    have hp : (3:ℝ) ≤ k+x+1 := by linarith [hx.1]
    have hw : 0 ≤ invRate k x := inv_nonneg.mpr (by linarith)
    have hw' : invRate k x ≤ 1/3 := by
      rw [invRate,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp
    have hz : 0 ≤ waiting k t x := (exp_pos _).le
    have hz' : waiting k t x ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith) ht))
    have hb : 0 ≤ 1-waiting k t x := by linarith
    have hb' : 1-waiting k t x ≤ 1 := by linarith
    have h₀ : 6*invRate k x^4*(1-waiting k t x) ≤ 6*(1/3:ℝ)^4*1 := by gcongr
    have h₁ : 6*invRate k x^3*t*waiting k t x ≤ 6*(1/3:ℝ)^3*2*1 := by gcongr
    have h₂ : 3*invRate k x^2*t^2*waiting k t x ≤ 3*(1/3:ℝ)^2*2^2*1 := by gcongr
    have h₃ : invRate k x*t^3*waiting k t x ≤ (1/3:ℝ)*2^3*1 := by gcongr
    rw [abs_le]
    constructor
    · linarith [show 0 ≤ 6*invRate k x^4*(1-waiting k t x) by positivity]
    linarith [show 0 ≤ 6*invRate k x^3*t*waiting k t x by positivity,
      show 0 ≤ 3*invRate k x^2*t^2*waiting k t x by positivity,
      show 0 ≤ invRate k x*t^3*waiting k t x by positivity]

end RenewableSelfRevision.Report

