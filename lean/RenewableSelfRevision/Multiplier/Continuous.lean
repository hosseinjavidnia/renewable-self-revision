import RenewableSelfRevision.Multiplier.Curve

/-!
# Attainment and continuity of the scalar multiplier

For q below one, the rescaling b = radius(q) x confines all useful
competitors to the fixed interval [0,1]. It extends continuously to q=0.
At q=1 the supremum is approached as b goes to infinity.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Robin Filter Real Set Topology

variable {b q r : ℝ}

def radius (q : ℝ) := π * √(q / (1-q))
def compactValue (s x : ℝ) := eigen (s*x) - π^2*x^2
def envelope (s : ℝ) := sSup (compactValue s '' Icc 0 1)

theorem continuous_compactValue : Continuous ↿compactValue := by
  exact (continuous_eigen.comp (continuous_fst.mul continuous_snd)).sub
    (continuous_const.mul (continuous_snd.pow 2))

theorem continuous_envelope : Continuous envelope :=
  isCompact_Icc.continuous_sSup continuous_compactValue

theorem radius_pos (hq : 0 < q) (hq' : q < 1) : 0 < radius q :=
  mul_pos pi_pos (sqrt_pos.mpr (div_pos hq (sub_pos.mpr hq')))

theorem radius_identity (hq : 0 < q) (hq' : q < 1) :
    (1/q-1)*radius q ^ 2 = π^2 := by
  rw [radius,mul_pow,sq_sqrt (div_pos hq (sub_pos.mpr hq')).le]
  have h := (sub_pos.mpr hq').ne'
  field_simp

theorem compact_eq (hq : 0 < q) (hq' : q < 1) (x : ℝ) :
    compactValue (radius q) x = value q (radius q * x) := by
  rw [value,compactValue,mul_pow,← mul_assoc,radius_identity hq hq']

theorem radius_cut (hq : 0 < q) (hq' : q < 1) (hb : radius q ≤ b) :
    value q b < 0 := by
  apply sub_neg.mpr
  refine (ground b).below.trans_le ?_
  exact (radius_identity hq hq').symm.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radius_pos hq hq').le hb 2) (penalty_nonneg hq hq'.le))

theorem envelope_achieved (s : ℝ) :
    ∃ x ∈ Icc (0:ℝ) 1, envelope s = compactValue s x ∧
      ∀ y ∈ Icc (0:ℝ) 1, compactValue s y ≤ compactValue s x := by
  have hc : Continuous (compactValue s) :=
    continuous_compactValue.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  refine ⟨x,hx,?_,fun _ hy => h hy⟩
  apply IsGreatest.csSup_eq
  exact ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact h hy⟩

theorem compact_representation (hq : 0 ≤ q) (hq' : q < 1) :
    K q = envelope (radius q) := by
  obtain ⟨x,hx,he,hm⟩ := envelope_achieved (radius q)
  have hlo := hm 0 ⟨le_rfl,zero_le_one⟩
  rw [compactValue,mul_zero,eigen_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hlo
  rw [he]
  rcases hq.eq_or_lt with rfl|hq
  · rw [K_zero]
    refine le_antisymm hlo ?_
    simp only [compactValue,radius,zero_div,sqrt_zero,mul_zero,zero_mul,eigen_zero]
    exact sub_le_self _ (by positivity)
  have hs := radius_pos hq hq'
  apply le_antisymm
  · apply K_le hq
    intro b hb
    rcases le_total b (radius q) with hb'|hb'
    · have h := hm (b / radius q) ⟨div_nonneg hb hs.le,(div_le_one hs).mpr hb'⟩
      rwa [compact_eq hq hq',mul_div_cancel₀ _ hs.ne'] at h
    · exact (radius_cut hq hq' hb').le.trans ((show 0 ≤ π^2/4 by positivity).trans hlo)
  · rw [compact_eq hq hq']
    exact value_le hq hq'.le (mul_nonneg hs.le hx.1)

theorem K_attained (hq : 0 < q) (hq' : q < 1) :
    ∃ b, 0 < b ∧ K q = value q b := by
  obtain ⟨x,hx,he,_⟩ := envelope_achieved (radius q)
  have h : K q = value q (radius q * x) := by
    rw [compact_representation hq.le hq',he,compact_eq hq hq']
  refine ⟨_,(mul_nonneg (radius_pos hq hq').le hx.1).lt_of_ne ?_,h⟩
  intro hz
  rw [← hz,value_zero] at h
  exact (K_gt_zero hq hq'.le).ne h.symm

theorem K_strictMono : StrictMonoOn K (Icc 0 1) := by
  intro q hq r hr hqr
  rcases hq.1.eq_or_lt with rfl|hq'
  · rw [K_zero]
    exact K_gt_zero hqr hr.2
  obtain ⟨b,hb,he⟩ := K_attained hq' (hqr.trans_le hr.2)
  rw [he]
  refine lt_of_lt_of_le ?_ (value_le (hq'.trans hqr) hr.2 hb.le)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right (sub_lt_sub_right
    (one_div_lt_one_div_of_lt hq' hqr) 1) (sq_pos_of_pos hb)) _

theorem K_continuous : ContinuousOn K (Icc 0 1) := by
  intro q hq
  rcases hq.2.eq_or_lt with rfl|hq'
  · apply tendsto_order.mpr
    rw [K_one]
    constructor
    · intro l hl
      obtain ⟨b,hb,he⟩ := (eventually_ge_atTop (0:ℝ) |>.and
        (eigen_limit.eventually_const_lt hl)).exists
      have ht : ContinuousAt (fun q => value q b) 1 := by
        unfold value
        fun_prop (disch := norm_num)
      have ht' := ht.tendsto.eventually_const_lt (show l < value 1 b by simpa [value] using he)
      filter_upwards [eventually_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds ht',
        eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (zero_lt_one : (0:ℝ)<1))]
        with r hr h hr'
      exact h.trans_le (value_le hr' hr.2 hb)
    · intro u hu
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      have h := K_strictMono.monotoneOn hr (right_mem_Icc.mpr zero_le_one) hr.2
      exact h.trans_lt (by rwa [K_one])
  have hc : ContinuousAt radius q := by
    unfold radius
    fun_prop (disch := exact (sub_pos.mpr hq').ne')
  have ht := continuous_envelope.continuousAt.comp hc
  rw [ContinuousWithinAt,compact_representation hq.1 hq']
  refine (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq')] with r hr hr'
  exact (compact_representation hr.1 hr').symm

end RenewableSelfRevision.Multiplier

