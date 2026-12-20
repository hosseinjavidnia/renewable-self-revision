import RenewableSelfRevision.Hardware.Bearing
import RenewableSelfRevision.Response.Impact

open Set Real Filter Topology RenewableSelfRevision.Learning RenewableSelfRevision.Formation RenewableSelfRevision.Predictor
open RenewableSelfRevision.Response
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

/-- Residence at each successive bridge, conditional on the elapsed time. -/
def traverse (k : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1,t => ∫ s in (0:ℝ)..t, k*exp (-(k*s))*traverse k n (t-s)

theorem erlang (k : ℝ) (n : ℕ) (t : ℝ) :
    traverse k n t = 1 - cdf n (k*t) := by
  induction n generalizing t with
  | zero => simp [traverse,cdf]
  | succ n ih =>
    simp_rw [traverse,ih]
    let F (s : ℝ) := -exp (-(k*s))*(1-cdf (n+1) (k*(t-s)))
    have hd (s : ℝ) : HasDerivAt F (k*exp (-(k*s))*(1-cdf n (k*(t-s)))) s := by
      have hh := ((hasDerivAt_id' s).const_mul k).neg.exp.neg
      have he := ((cdf_deriv n _).comp s (((hasDerivAt_id' s).const_sub t).const_mul k)).const_sub 1
      convert hh.mul he using 1
      simp only [Function.comp_apply,Pi.neg_apply]
      rw [cdf_succ]
      ring
    have hc : Continuous (fun s => k*exp (-(k*s))*(1-cdf n (k*(t-s)))) :=
      (continuous_const.mul (by fun_prop)).mul (continuous_const.sub
        ((cdf_continuous n).comp (by fun_prop : Continuous (fun s : ℝ => k*(t-s)))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hc.intervalIntegrable _ _)]
    simp [F,cdf_zero]

theorem path_rate {d : ℕ} (hd : 0 < d) {t p : ℝ} (ht : 0 < t) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ k : ℝ, 0 < k ∧ traverse k d t = p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨K,hK,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((cdf_decays (n+1)).eventually (gt_mem_nhds (sub_pos.mpr hp.2)))).exists
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' hK.le (cdf_continuous (n+1)).continuousOn
    (show 1-p ∈ Icc (cdf (n+1) K) (cdf (n+1) 0) from
      ⟨hh.le,by rw [cdf_zero];linarith [hp.1]⟩)
  have he : x ≠ 0 := by intro he;rw [he,cdf_zero] at h;linarith [hp.1]
  exact ⟨x/t,div_pos (lt_of_le_of_ne hx.1 he.symm) ht, by
    rw [erlang, div_mul_cancel₀ _ ht.ne',h];ring⟩

theorem drive {b t l h : ℝ} (hb : 0 < b) (ht : 0 < t) (hl : 0 < l)
    (hh : l < h) (hh' : h < 1) :
    ∃ k K, 0 < k ∧ k < K ∧
      let k₀ := √(k*K)
      let J := log (K/k)/2
      0 < J ∧ repair (k₀ * exp (-J)) b t = l ∧ repair (k₀ * exp J) b t = h := by
  obtain ⟨k,hk,hv⟩ := hit_rate hb ht (show l ∈ Ioo (0:ℝ) 1 from ⟨hl,hh.trans hh'⟩)
  obtain ⟨K,hK,hw⟩ := hit_rate hb ht (show h ∈ Ioo (0:ℝ) 1 from ⟨hl.trans hh,hh'⟩)
  have he : k < K := by
    by_contra! h'
    linarith [repair_mono hK.le hb.le ht.le h']
  refine ⟨k,K,hk,he,?_⟩
  intro k₀ J
  have hp := Real.sq_sqrt (mul_pos hk hK).le
  have hh : exp J ^ 2 = K/k := by
    rw [sq,←exp_add,show J+J = log (K/k) by unfold J;ring,exp_log (by positivity)]
  have he' : k₀ * exp J = K := by
    apply (sq_eq_sq₀ (by unfold k₀; positivity) hK.le).mp
    rw [mul_pow,hh,show k₀^2 = k*K from hp]
    field_simp
  have hl' : k₀ * exp (-J) = k := by
    rw [exp_neg,←div_eq_mul_inv,div_eq_iff (exp_pos J).ne']
    apply mul_right_cancel₀ (exp_pos J).ne'
    rw [he',mul_assoc,←sq,hh,mul_div_cancel₀ _ hk.ne']
  exact ⟨div_pos (log_pos ((one_lt_div hk).mpr he)) (by norm_num),hl' ▸ hv,he' ▸ hw⟩

end RenewableSelfRevision.Hardware.Bearing



namespace RenewableSelfRevision.Hardware.Bearing

theorem shutter {t p : ℝ} (ht : 0 < t) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ k : ℝ, 0 < k ∧ exp (-(k*t)) = p := by
  refine ⟨-log p/t,div_pos (neg_pos.mpr (log_neg hp.1 hp.2)) ht,?_⟩
  rw [div_mul_cancel₀ _ ht.ne',neg_neg,exp_log hp.1]

theorem total_bias {t p q : ℝ} (ht : 0 < t) (hp : p ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (1/2:ℝ) 1) :
    let j := log (q/(1-q))/2
    0 < j ∧ bias j = q ∧ ∃ a : ℝ, 0 < a ∧
      1-exp (-((a*exp j+a*exp (-j))*t)) = p := by
  intro j
  have hh : 0 < q := by linarith [hq.1]
  have hl := sub_pos.mpr hq.2
  obtain ⟨k,hk,h⟩ := shutter ht (show 1-p ∈ Ioo (0:ℝ) 1 from
    ⟨sub_pos.mpr hp.2,by linarith [hp.1]⟩)
  refine ⟨div_pos (log_pos ((one_lt_div hl).mpr (by linarith [hq.1]))) (by norm_num),
    ?_, k/(exp j+exp (-j)),by positivity,?_⟩
  · rw [bias,exp_neg,show 2*j = log (q/(1-q)) by unfold j; ring,exp_log (div_pos hh hl)]
    field_simp
    ring
  rw [←mul_add,div_mul_cancel₀ _ (by positivity),h];ring

theorem factors {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ a ∈ Ioo (0:ℝ) 1, a^m = p := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨exp (log p / m),⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (log_neg hp.1 hp.2) h)⟩,?_⟩
  rw [←exp_nat_mul,mul_div_cancel₀ _ h.ne',exp_log hp.1]

theorem wet {k t p : ℝ} (hk : 0 < k) (hp : p < 1) :
    ∃ T : ℝ, t < T ∧ p < 1-exp (-(k*T)) := by
  have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk))
  obtain ⟨T,hT,h⟩ := ((eventually_gt_atTop t).and
    (he.eventually (gt_mem_nhds (sub_pos.mpr hp)))).exists
  exact ⟨T,hT,by linarith [show exp (-(k*T)) < 1-p from h]⟩

end RenewableSelfRevision.Hardware.Bearing
