import RenewableSelfRevision.Report.Slopes
import RenewableSelfRevision.Learning.Hazard
import RenewableSelfRevision.Learning.Weighted

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Response Learning

def enlarge {f : ℝ → ℝ} {M T h : ℝ} (F : Third f h M) (hM : M ≤ T) :
    Third f h T where
  d := F.d
  e := F.e
  u := F.u
  first := F.first
  second := F.second
  third := F.third
  bound x hx := (F.bound x hx).trans hM

def mixThird {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {M h : ℝ}
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1)
    (F : ∀ i, Third (f i) h M) : Third (fun x => ∑ i, w i*f i x) h M where
  d x := ∑ i, w i*(F i).d x
  e x := ∑ i, w i*(F i).e x
  u x := ∑ i, w i*(F i).u x
  first x hx := HasDerivAt.fun_sum fun i _ => ((F i).first x hx).const_mul _
  second x hx := HasDerivAt.fun_sum fun i _ => ((F i).second x hx).const_mul _
  third x hx := HasDerivAt.fun_sum fun i _ => ((F i).third x hx).const_mul _
  bound x hx := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb (i : ι) : |w i*(F i).u x| ≤ w i*M := by
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left ((F i).bound x hx) (hw _)
    have hh := sum_le_sum (s:=univ) (fun i _ => hb i)
    rwa [← sum_mul,hs,one_mul] at hh

def repairThird {k t h a b : ℝ} (hk : 3 ≤ k-h+1) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (ha : |a| ≤ 3) (hb : |b| ≤ 3) (c : ℝ) :
    Third (fun x => a*safeRace k t x+b*waiting k t x+c) h 300 :=
  enlarge (affineThird (safeThird hk ht ht') (waitThird hk ht ht') a b c) (by linarith)

theorem repair_law {k t x : ℝ} (hk : 0 < k+x+1) :
    repair (k+x) 1 t = safeRace k t x - waiting k t x := by
  rw [repair_eq _ _ _ hk,safeRace,waiting,invRate]
  field_simp
  ring

theorem short_work (w z a u b v : ℝ) :
    let S := z*(a+u)*(b+v)
    S*w-z*(a*(b+v)+b*(a+u))/1000 - (1-S) =
    z*((w+1)*(b+v)-(2*b+v)/1000)*(a+u)+z*(b+v)/1000*u-1 := by
  dsimp only
  ring

theorem sigmoid_range : |log 19| ≤ 3 := by
  have hh : (19:ℝ) < exp 3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact lt_of_lt_of_le (b:=(2.7:ℝ)^3) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3)
  rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
  exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr hh).le

def routedThird {b r h a : ℝ} (hr : |r| ≤ 3) (ha : |a| ≤ 2) (c : ℝ) :
    Third (fun x => a*logistic b r x+0*(0:ℝ)+c) h 300 :=
  enlarge (affineThird (logisticThird b r h hr) (constantThird 0 h) a 0 c) (by linarith)

def survivalColumn {r h a : ℝ} (hr : 0 ≤ r) (hh : decay r (-h) ≤ 1) (ha : |a| ≤ 2)
    (c : ℝ) : Third (fun x => a*survival r x+0*(0:ℝ)+c) h 300 :=
  enlarge (affineThird (survivalThird r h hr hh) (constantThird 0 h) a 0 c) (by linarith)

theorem short_slope (A r : ℝ) :
    HasDerivAt (fun x => 2*A*survival (2*r) x-1) (4*r*exp (-2*r)*A) 0 := by
  convert ((survival_d (2*r) 0).const_mul (2*A)).sub_const 1 using 1
  simp [survival,decay]
  ring

theorem signed_diagnostic {h : ℝ} {f : ℝ → ℝ} (hh : 0<h)
    (hf : Third f h 300) :
    |(f h-f (-h))/(2*h)-deriv f 0| ≤ 50*h^2 :=
  (hf.central hh).trans_eq (by ring)

theorem paid_column {h xp xm E A : ℝ} {f : ℝ → ℝ} (hh : 0<h) (hf : Third f h 300)
    (hp : |xp-f h| ≤ E) (hm : |xm-f (-h)| ≤ E) (hc : 2*E ≤ h*A/2)
    (hb : 50*h^2 ≤ A/4) : |(xp-xm)/(2*h)-deriv f 0| ≤ A := by
  have he : |(xp-xm)/(2*h)-(f h-f (-h))/(2*h)| ≤ A/4 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*h),
      div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hm).1,(abs_le.mp hm).2]
  exact (abs_sub_le _ ((f h-f (-h))/(2*h)) _).trans
    (by linarith [signed_diagnostic hh hf,sq_nonneg h])

end RenewableSelfRevision.Report

