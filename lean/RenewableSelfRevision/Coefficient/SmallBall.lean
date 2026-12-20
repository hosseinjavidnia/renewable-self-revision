import RenewableSelfRevision.Coefficient.Return
import RenewableSelfRevision.Wiener.Window

/-!
# Exponential lower bound for confinement on the whole time interval

A path maintained in the doubled ball must finish each complete unit in the inner
ball. A final chord returning the endpoint to zero restores this condition with a
uniformly positive probability. Only the finite-dimensional range of L is used.
-/

namespace RenewableSelfRevision.Coefficient
open Set MeasureTheory RenewableSelfRevision.Wiener
open scoped NNReal

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ι → ℝ) →L[ℝ] E)

abbrev carrierSpace := LinearMap.range L.toLinearMap

def confined (δ : ℝ) (n : ℕ) : Set C(ℝ≥0,E) :=
  {w | w 0 = 0 ∧ w n ∈ carrierSpace L ∧ ‖w n‖ ≤ δ ∧
    ∀ t : ℝ≥0, t ≤ n → ‖w t‖ ≤ 2*δ}

def closingBall (δ : ℝ) (x : E) : Set C(ℝ≥0,E) :=
  (restrictPath 1 ⁻¹' Metric.ball (segment (-x)) δ) ∩
    {w | w 0 = 0 ∧ w 1 ∈ carrierSpace L}

theorem closingBall_bound {δ : ℝ} (hd : 0 < δ) {x : E} (hx : ‖x‖ ≤ δ)
    {w : C(ℝ≥0,E)} (hw : w ∈ closingBall L δ x) :
    ‖x + w 1‖ ≤ δ ∧ ∀ t : ℝ≥0, t ≤ 1 → ‖x + w t‖ ≤ 2*δ := by
  have he (t : ℝ≥0) (ht : t ≤ 1) : ‖w t + (t:ℝ) • x‖ < δ := by
    have hh := (ContinuousMap.dist_lt_iff hd).mp
      (Metric.mem_ball.mp hw.1) ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩
    change dist (w t) ((t:ℝ) • (-x)) < δ at hh
    simpa [dist_eq_norm, sub_eq_add_neg] using hh
  refine ⟨by simpa [add_comm] using (he 1 le_rfl).le, fun t ht => ?_⟩
  have h₀ : (t:ℝ) ≤ 1 := by exact_mod_cast ht
  have hr : ‖(1-(t:ℝ)) • x‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h₀)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.coe_nonneg])).trans hx
  rw [show x + w t = (1-(t:ℝ)) • x + (w t + (t:ℝ) • x) by module]
  exact (norm_add_le _ _).trans (by linarith [he t ht])

theorem confined_splice {δ : ℝ} (hd : 0 < δ) {n : ℕ} {w v : C(ℝ≥0,E)}
    (hw : w ∈ confined L δ n) (hv : v ∈ closingBall L δ (w n)) :
    splice n (w,v) ∈ confined L δ (n+1) := by
  have hh := closingBall_bound L hd hw.2.2.1 hv
  have he : splice n (w,v) (↑(n+1) : ℝ≥0) = w n + v 1 := by simp [splice]
  refine ⟨by simp [splice, hw.1, hv.2.1], he.symm ▸
    (carrierSpace L).add_mem hw.2.1 hv.2.2, by rw [he]; exact hh.1, ?_⟩
  intro t ht
  rcases le_total t n with hs | hs
  · simpa [splice, min_eq_left hs, tsub_eq_zero_of_le hs, hv.2.1] using hw.2.2.2 t hs
  · have hb : t - n ≤ 1 := tsub_le_iff_right.mpr (by simpa [add_comm] using ht)
    simpa [splice, min_eq_right hs] using hh.2 (t - n) hb

variable [Fintype ι] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem carrier_closed : IsClosed (carrierSpace L : Set E) :=
  (carrierSpace L).closed_of_finiteDimensional

theorem confined_measurable (δ : ℝ) (n : ℕ) : MeasurableSet (confined L δ n) := by
  have he : {w : C(ℝ≥0,E) | ∀ t : ℝ≥0, t ≤ n → ‖w t‖ ≤ 2*δ} =
      ⋂ t : ℝ≥0, ⋂ _ : t ≤ n, {w | ‖w t‖ ≤ 2*δ} := by ext; simp
  refine MeasurableSet.inter (measurableSet_eq_fun (eval_measurable _) measurable_const)
    (MeasurableSet.inter ((carrier_closed L).measurableSet.preimage (eval_measurable _))
    (MeasurableSet.inter (measurableSet_le (eval_measurable _).norm measurable_const) ?_))
  change MeasurableSet {w : C(ℝ≥0,E) | ∀ t : ℝ≥0, t ≤ n → ‖w t‖ ≤ 2*δ}
  rw [he]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_eval_const _).norm continuous_const).measurableSet

theorem closingBall_measurable (δ : ℝ) (x : E) : MeasurableSet (closingBall L δ x) :=
  (Metric.isOpen_ball.measurableSet.preimage (restrictPath_measurable 1)).inter
    ((measurableSet_eq_fun (eval_measurable _) measurable_const).inter
      ((carrier_closed L).measurableSet.preimage (eval_measurable _)))

theorem in_carrier (t : ℝ≥0) : ∀ᵐ w ∂law L, w t ∈ carrierSpace L := by
  rw [law]
  apply (ae_map_iff (path_measurable L).aemeasurable
    ((carrier_closed L).measurableSet.preimage (eval_measurable _))).mpr
  exact Filter.Eventually.of_forall fun ω => ⟨driver 0 t ω, rfl⟩



variable [CompleteSpace E]

theorem closingBall_uniform {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ carrierSpace L, ‖x‖ ≤ δ →
      c ≤ (law L).real (closingBall L δ x) := by
  let chord (x : carrierSpace L) := segment (-x.val)
  have hc : Continuous chord := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : carrierSpace L × Time 1 => p.2.val • (-p.1.val))
    fun_prop
  have hh := (isCompact_closedBall (0 : carrierSpace L) δ).image hc
  have hp : ∀ b ∈ chord '' Metric.closedBall 0 δ,
      0 < (window L 1).real (Metric.ball b (δ / 2)) := by
    rintro _ ⟨x, _, rfl⟩
    obtain ⟨v,hv⟩ := (carrierSpace L).neg_mem x.property
    change L v = -x.val at hv
    unfold chord
    rw [← hv]
    exact ball_pos L v (half_pos hd)
  obtain ⟨c,hc₀,hcb⟩ := compact_tube_mass (window L 1) hh hd hp
  refine ⟨min c 1, lt_min hc₀ one_pos, min_le_right _ _, fun x hx hxδ => ?_⟩
  have hx' : (⟨x,hx⟩ : carrierSpace L) ∈ Metric.closedBall 0 δ := by
    simpa [Metric.mem_closedBall] using hxδ
  have h := hcb _ (mem_image_of_mem chord hx')
  rw [Measure.real_def, window,
    Measure.map_apply (restrictPath_measurable 1) Metric.isOpen_ball.measurableSet] at h
  refine ((min_le_left c 1).trans h).trans_eq (measureReal_congr ?_)
  filter_upwards [starts_zero L, in_carrier L 1] with w hw hw'
  exact propext ⟨fun h₀ => ⟨h₀,hw,hw'⟩, fun h₀ => h₀.1⟩

theorem confined_lower {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    (hcb : ∀ x ∈ carrierSpace L, ‖x‖ ≤ δ →
      c ≤ (law L).real (closingBall L δ x)) (n : ℕ) :
    c^n ≤ (law L).real (confined L δ n) := by
  induction n with
  | zero =>
    have he : confined L δ 0 =ᵐ[law L] univ := by
      filter_upwards [starts_zero L] with w hw
      change (w ∈ confined L δ 0) = (w ∈ univ)
      apply propext
      simp only [mem_univ, iff_true, confined, mem_setOf, Nat.cast_zero, hw, norm_zero,
        Submodule.zero_mem, hd.le, true_and]
      intro t ht
      rw [le_zero_iff.mp ht, hw, norm_zero]
      positivity
    simp [measureReal_congr he, Measure.real_def]
  | succ n ih =>
    let P := confined L δ n
    let Q := splice (n:ℝ≥0) ⁻¹' confined L δ (n+1)
    have hP : MeasurableSet P := confined_measurable L _ _
    have hQ : MeasurableSet Q :=
      (confined_measurable L _ _).preimage (splice_measurable _)
    have he : ((law L).prod (law L)).real Q = (law L).real (confined L δ (n+1)) :=
      congrArg ENNReal.toReal ((splice_law L n).measure_preimage
        (confined_measurable L _ _).nullMeasurableSet)
    have hp : Integrable (P.indicator (1 : C(ℝ≥0,E) → ℝ)) (law L) :=
      (integrable_const _).indicator hP
    have hq : Integrable (Q.indicator (1 : C(ℝ≥0,E) × C(ℝ≥0,E) → ℝ))
        ((law L).prod (law L)) := (integrable_const _).indicator hQ
    have hh := prefix_suffix_lower hp hq (indicator_nonneg (fun _ _ => one_pos.le))
      hc.le (show (0:ℝ) ≤ 1 from one_pos.le) (by
        intro w hw
        have hw' : w ∈ P := by
          by_contra hn
          rw [indicator_of_notMem hn] at hw
          exact lt_irrefl _ hw
        refine ⟨closingBall L δ (w n), closingBall_measurable L _ _,
          hcb _ hw'.2.1 hw'.2.2.1, fun v hv => ?_⟩
        have hv' : (w,v) ∈ Q := confined_splice L hd hw' hv
        rw [indicator_of_mem hw', indicator_of_mem hv', one_mul]
        exact le_rfl)
    rw [integral_indicator_one hP, integral_indicator_one hQ, he, mul_one] at hh
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih hc.le).trans hh



/-- A continuous-time exponential estimate in the ambient norm, uniform over the horizon.
The driving map may have any rank. -/
theorem wiener_small_ball {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 ≤ T → Real.exp (-A*(T+1)) ≤
      (law L).real {w | ∀ t ∈ Icc (0:ℝ) T, ‖w t.toNNReal - w 0‖ ≤ ε} := by
  obtain ⟨c,hc,hc₁,hcb⟩ := closingBall_uniform L (half_pos he)
  have hn := Real.log_nonpos hc.le hc₁
  refine ⟨-Real.log c, neg_nonneg.mpr hn, fun T hT => ?_⟩
  let n := ⌈T⌉₊
  calc
    _ ≤ Real.exp ((n:ℝ) * Real.log c) := by
      rw [neg_neg, mul_comm]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_right (Nat.ceil_lt_add_one hT).le hn)
    _ = c^n := by rw [Real.exp_nat_mul, Real.exp_log hc]
    _ ≤ (law L).real (confined L (ε / 2) n) :=
      confined_lower L (half_pos he) hc hcb n
    _ ≤ _ := by
      refine measureReal_mono ?_
      intro w hw t ht
      have hh : t.toNNReal ≤ (n:ℝ≥0) := by
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal _ ht.1, NNReal.coe_natCast]
        exact ht.2.trans (Nat.le_ceil T)
      simpa [hw.1, show 2 * (ε/2) = ε by ring] using hw.2.2.2 t.toNNReal hh


end RenewableSelfRevision.Coefficient


