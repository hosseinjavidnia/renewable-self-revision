import RenewableSelfRevision.Tenure.Retention

noncomputable section
namespace RenewableSelfRevision.Tenure.Case
open Formation Filter Topology
open scoped Classical
variable (C : Case) {T t x u w : ℝ}

theorem credit_le (hT : C.wait ≤ T) : C.credit T ≤ T := by
  unfold credit
  linarith [mul_nonneg (sub_nonneg.mpr C.grip.2) (sub_nonneg.mpr hT)]

/-- w also allows serviced changes on agreeing and exceptional draws.
All changes are pooled before the single grip inequality. -/
theorem pooled {z : ℝ} (hT : C.wait ≤ T) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hw : 0 ≤ w) (ht : t ≤ w + z*C.H/2) (hx : x ≤ C.σ*t)
    (hu : u+w ≤ C.δ+C.H/2+(1-z)*C.J/2) :
    (u+x)*T+(t-x)*C.wait ≤ C.rival T := by
  have hh := C.one_step (t:=t-w) (x:=C.σ*(t-w)) hT hz
    (by linarith) le_rfl hu
  have hc := C.averaged hT hx
  have hb := mul_le_mul_of_nonneg_left (C.credit_le hT) hw
  unfold credit at hc hb
  linarith

theorem monotone (D : Case) (he : C.ξ = D.ξ) (hh : C.H = D.H) (hj : C.J = D.J)
    (hd : C.δ = D.δ) (hs : C.σ ≤ D.σ) (hb : C.b ≤ D.b) :
    C.bound ≤ D.bound := by
  have hl : C.wait ≤ D.wait := by
    rw [wait,wait,he]
    exact one_div_le_one_div_of_le (D.denom D.passive.2)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hb D.eroded.1.le) _)
  have ht := D.least.mp le_rfl
  have hc : C.credit D.bound ≤ D.credit D.bound := by
    unfold credit
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.1),
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr C.grip.2)]
  apply C.least.mpr
  refine ⟨hl.trans ht.1,le_trans ?_ ht.2⟩
  rw [response,response,rival,rival,he,hh,hj,hd]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (max_le_max le_rfl
      (mul_le_mul_of_nonneg_left hc D.aligned.1)) (by norm_num))) D.eroded.1.le)

theorem history {I : Type*} [Fintype I] (P : Cohort C.ξ)
    (f a b : ℕ → I → ℝ)
    (hf : ∀ n i, 0 ≤ f n i)
    (hp : ∀ n, ∑ i, f n i = P.p n)
    (ha : ∀ n, ∑ i, f n i * a n i = P.p (n+1))
    (hb : ∀ n, ∑ i, f n i * b n i = P.w n)
    (h : ∀ n i, a n i*C.bound+b n i ≤ C.rival C.bound) :
    P.T ≤ C.bound := by
  apply C.upper
  intro n
  rw [←ha,←hb,←hp,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_assoc,←mul_add]
    exact mul_le_mul_of_nonneg_left (h n i) (hf n i)

end RenewableSelfRevision.Tenure.Case
