import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical

theorem integrate_bound {f g df dg : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ x ∈ Icc 0 h, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Icc 0 h, HasDerivAt g (dg x) x)
    (he : ∀ x ∈ Icc 0 h, |df x| ≤ dg x) {x : ℝ} (hx : x ∈ Icc 0 h) :
    |f x-f 0| ≤ g x-g 0 := by
  have monotone {u p : ℝ → ℝ} (hu : ∀ a ∈ Icc 0 h, HasDerivAt u (p a) a)
      (hp : ∀ a ∈ Icc 0 h, 0 ≤ p a) : u 0 ≤ u x :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
      (fun a ha => (hu a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hu a (interior_subset ha)).hasDerivWithinAt)
      (fun a ha => hp a (interior_subset ha)) (left_mem_Icc.mpr hh) hx hx.1
  have hl := monotone (u:=g+f) (p:=dg+df)
    (fun a ha => (hg a ha).add (hf a ha)) (fun a ha => by
      rw [Pi.add_apply]; linarith [(abs_le.mp (he a ha)).1])
  have hu := monotone (u:=g-f) (p:=dg-df)
    (fun a ha => (hg a ha).sub (hf a ha)) (fun a ha =>
      sub_nonneg.mpr (abs_le.mp (he a ha)).2)
  simp only [Pi.add_apply,Pi.sub_apply] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

structure Third (f : ℝ → ℝ) (h M : ℝ) where
  d : ℝ → ℝ
  e : ℝ → ℝ
  u : ℝ → ℝ
  first : ∀ x ∈ Icc (-h) h, HasDerivAt f (d x) x
  second : ∀ x ∈ Icc (-h) h, HasDerivAt d (e x) x
  third : ∀ x ∈ Icc (-h) h, HasDerivAt e (u x) x
  bound : ∀ x ∈ Icc (-h) h, |u x| ≤ M

variable {h M : ℝ} {f : ℝ → ℝ}

theorem swap_deriv {x z : ℝ} (hf : HasDerivAt f z (-x)) :
    HasDerivAt (fun y => f (-y)) (-z) x := by
  simpa [Function.comp_def] using hf.comp (h:=fun y => -y) x (hasDerivAt_id' x).neg

theorem Third.central (H : Third f h M) (hh : 0 < h) :
    |(f h-f (-h))/(2*h)-deriv f 0| ≤ M*h^2/6 := by
  have pos (x : ℝ) (hx : x ∈ Icc 0 h) : x ∈ Icc (-h) h := ⟨by linarith [hx.1],hx.2⟩
  have neg (x : ℝ) (hx : x ∈ Icc 0 h) : -x ∈ Icc (-h) h :=
    ⟨neg_le_neg hx.2,by linarith [hx.1]⟩
  let A := fun x => H.e x-H.e (-x)
  have he (x : ℝ) (hx : x ∈ Icc 0 h) : |A x| ≤ 2*M*x := by
    have hb := integrate_bound (f:=A) (g:=fun t => 2*M*t)
      (df:=fun t => H.u t - -H.u (-t)) (dg:=fun _ => 2*M*1) hh.le
      (fun t ht => (H.third t (pos _ ht)).fun_sub (swap_deriv (H.third _ (neg _ ht))))
      (fun t _ => (hasDerivAt_id' t).const_mul _) (fun t ht => by
        simp only [sub_neg_eq_add,mul_one,two_mul]
        exact (abs_add_le ..).trans (add_le_add (H.bound t (pos _ ht)) (H.bound _ (neg _ ht)))) hx
    simpa [A] using hb
  let B := fun x => H.d x+H.d (-x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 h) : |B x-B 0| ≤ M*x^2 := by
    have hb := integrate_bound (f:=B) (g:=fun t => M*t^2)
      (df:=fun t => H.e t + -H.e (-t)) (dg:=fun t => 2*M*t) hh.le
      (fun t ht => (H.second t (pos _ ht)).fun_add (swap_deriv (H.second _ (neg _ ht))))
      (fun t _ => by convert ((hasDerivAt_id' t).pow 2).const_mul M using 1;norm_num;ring)
      (fun t ht => by simpa [A,sub_eq_add_neg] using he t ht) hx
    simpa using hb
  let C := fun x => f x-f (-x)-B 0*x
  have hc := integrate_bound (f:=C) (g:=fun t => M*t^3/3)
    (df:=fun t => B t-B 0) (dg:=fun t => M*t^2) hh.le (fun t ht => by
      simpa [B,C,sub_eq_add_neg] using
        ((H.first t (pos _ ht)).fun_sub (swap_deriv (H.first _ (neg _ ht)))).fun_sub
          ((hasDerivAt_id' t).const_mul (B 0))) (fun t _ => by
      convert (((hasDerivAt_id' t).pow 3).const_mul M).div_const 3 using 1;norm_num;ring)
    hd (right_mem_Icc.mpr hh.le)
  simp only [C,B,neg_zero,mul_zero,sub_self,sub_zero,zero_pow (by decide : 3 ≠ 0),
    zero_div] at hc
  rw [(H.first 0 ⟨by linarith,hh.le⟩).deriv,abs_le] 
  rw [abs_le] at hc
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith [hc.1]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith [hc.2]


theorem Third.paid (H : Third f h M) (h0 : 0 < h)
    {xp xm sp sm bplus bminus V r : ℝ}
    (tp : |sp - f h| ≤ bplus) (tm : |sm - f (-h)| ≤ bminus)
    (ep : |xp - sp| ≤ 2*V*r) (em : |xm - sm| ≤ 2*V*r) :
    |(xp-xm)/(2*h) - deriv f 0| ≤
      2*V*r/h + (bplus+bminus)/(2*h) + M*h^2/6 := by
  have hh := H.central h0
  have ht : |(xp-xm)/(2*h) - (f h-f (-h))/(2*h)| ≤
      2*V*r/h + (bplus+bminus)/(2*h) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2*h),
      div_le_iff₀ (by positivity), abs_le]
    rw [abs_le] at tp tm ep em
    rw [add_mul, mul_left_comm _ (2:ℝ), div_mul_cancel₀ _ h0.ne',
      div_mul_cancel₀ _ (by positivity)]
    constructor <;> linarith
  exact (abs_sub_le _ _ _).trans (add_le_add ht hh)




end RenewableSelfRevision.Response
