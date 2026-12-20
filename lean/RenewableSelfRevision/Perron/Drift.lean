import RenewableSelfRevision.Perron.Analytic
import RenewableSelfRevision.Perron.Dual
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Drift, rarity of low current, and positive pressure roots. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Filter Finset
open scoped Topology
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (P : Block S A)
  (Y : S → A → ℝ) (o : S)

theorem slope_right :
    Tendsto (fun s : ℝ => (P.pressure Y s - P.pressure Y 0) / s) (𝓝[>] 0)
      (𝓝 (P.localMean Y o)) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (P.pressure_zero_regular Y o).2).2
  simpa only [slope_fun_def_field,sub_zero] using h

theorem slope_left :
    Tendsto (fun s : ℝ => (P.pressure Y (-s) - P.pressure Y 0) / (-s)) (𝓝[>] 0)
      (𝓝 (P.localMean Y o)) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (P.pressure_zero_regular Y o).2).1
  simp only [slope_fun_def_field,sub_zero] at h
  exact h.comp (show Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[<] 0) from by
    simpa using tendsto_neg_nhdsGT (a := (0:ℝ)))

theorem tilt_left {r : ℝ} (hr : r < P.localMean Y o) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), P.pressure Y (-s) + s*r < P.pressure Y 0 := by
  filter_upwards [(P.slope_left Y o).eventually (lt_mem_nhds hr),self_mem_nhdsWithin] with s h hs
  have hh := (lt_div_iff_of_neg (neg_neg_of_pos (show 0 < s from hs))).mp h
  linarith

theorem tilt_right {r : ℝ} (hr : P.localMean Y o < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), P.pressure Y s < P.pressure Y 0 + s*r := by
  filter_upwards [(P.slope_right Y o).eventually (gt_mem_nhds hr),self_mem_nhdsWithin] with s h hs
  have hh := (div_lt_iff₀ (show 0 < s from hs)).mp h
  linarith

theorem cycle_unbounded (i : S) (w : List A) (hw : 0 < P.weight i w)
    (hclosed : P.eigen.law.last i w = i) (hpos : 0 < P.eigen.law.accumulated Y i w) :
    Tendsto (P.pressure Y) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let u := P.eigen.law.accumulated Y i w
  filter_upwards [eventually_gt_atTop ((w.length*b - Real.log (P.weight i w)) / u)] with t ht
  have hh := (div_lt_iff₀ hpos).mp ht
  have hb : (w.length : ℝ) * b < w.length * P.pressure Y t :=
    lt_of_lt_of_le (by linarith) (P.cycle_bound Y t i w hw hclosed)
  exact (lt_of_mul_lt_mul_left hb (Nat.cast_nonneg w.length)).le

theorem derivative_positive_at_root (hm : P.localMean Y o < 0)
    {t : ℝ} (ht : 0 < t) (hz : P.pressure Y t = P.pressure Y 0) :
    0 < (P.tilt Y t).localMean Y o := by
  obtain ⟨s,hs,hst⟩ := ((P.tilt_right Y o hm).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ht))).exists
  have hh := P.pressure_tangent Y o t s
  rw [hz] at hh
  by_contra! h
  linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hst.le) h]

theorem root_unique (hm : P.localMean Y o < 0) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hzs : P.pressure Y s = P.pressure Y 0)
    (hzt : P.pressure Y t = P.pressure Y 0) : s = t := by
  have step (x y : ℝ) (hx : 0 < x)
      (hzx : P.pressure Y x = P.pressure Y 0)
      (hzy : P.pressure Y y = P.pressure Y 0) : y ≤ x := by
    by_contra! h
    have hh := P.pressure_tangent Y o x y
    rw [hzx,hzy] at hh
    linarith [mul_pos (sub_pos.mpr h) (P.derivative_positive_at_root Y o hm hx hzx)]
  exact le_antisymm (step t s ht hzt hzs) (step s t hs hzs hzt)

theorem root_exists (hm : P.localMean Y o < 0) (i : S) (w : List A)
    (hw : 0 < P.weight i w) (hclosed : P.eigen.law.last i w = i)
    (hpos : 0 < P.eigen.law.accumulated Y i w) :
    ∃! t, 0 < t ∧ P.pressure Y t = P.pressure Y 0 := by
  obtain ⟨s,hs,hs0⟩ := ((P.tilt_right Y o hm).and self_mem_nhdsWithin).exists
  rw [mul_zero,add_zero] at hs
  obtain ⟨r,hr,hrs⟩ := (((P.cycle_unbounded Y i w hw hclosed hpos).eventually
    (eventually_gt_atTop (P.pressure Y 0))).and (eventually_gt_atTop s)).exists
  obtain ⟨t,ht,hz⟩ := intermediate_value_Ioo hrs.le
    (P.pressure_continuous Y).continuousOn (show P.pressure Y 0 ∈
      Set.Ioo (P.pressure Y s) (P.pressure Y r) from ⟨hs,hr⟩)
  have ht0 : 0 < t := lt_trans hs0 ht.1
  exact ⟨t,⟨ht0,hz⟩,fun _ hu => P.root_unique Y o hm hu.1 ht0 hu.2 hz⟩

theorem normalized_root (Q : Markov.Law S A) (hm : Q.mean o (Q.row Y) < 0) (i : S) (w : List A)
    (hw : 0 < Q.weightPath i w) (hclosed : Q.last i w = i) (hpos : 0 < Q.accumulated Y i w) :
    ∃! t, 0 < t ∧ ((ofLaw Q).tilt Y t).eigen.root = 1 := by
  have hr := (ofLaw Q).root_exists Y o (by rwa [localMean_ofLaw]) i w
    (by rwa [weight_ofLaw]) (by rwa [law_ofLaw]) (by rwa [law_ofLaw])
  have he (t : ℝ) : (ofLaw Q).pressure Y t = 0 ↔ ((ofLaw Q).tilt Y t).eigen.root = 1 := by
    rw [← Real.exp_injective.eq_iff,pressure, Real.exp_log ((ofLaw Q).tilt Y t).eigen.pos,
      Real.exp_zero]
  simpa only [pressure_ofLaw_zero,he] using hr

theorem normalized_derivative (Q : Markov.Law S A) (hm : Q.mean o (Q.row Y) < 0)
    {t : ℝ} (ht : 0 < t) (hz : ((ofLaw Q).tilt Y t).eigen.root = 1) :
    0 < ((ofLaw Q).tilt Y t).localMean Y o ∧
    HasDerivAt ((ofLaw Q).pressure Y) (((ofLaw Q).tilt Y t).localMean Y o) t := by
  refine ⟨(ofLaw Q).derivative_positive_at_root Y o (by rwa [localMean_ofLaw]) ht ?_,
    ((ofLaw Q).pressure_regular Y o t).2⟩
  rw [pressure_ofLaw_zero, pressure, hz, Real.log_one]

/-- Low current is exponentially rare even if the successful subset also has
funding or other restrictions. All constants are uniform in the start. -/
theorem rare_low_current {r : ℝ} (hr : r < P.localMean Y o) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (i : S) (n : ℕ) (F : Finset (List A)),
      (∀ w ∈ F, List.length w = n) →
      (∀ w ∈ F, 0 < P.weight i w → P.eigen.law.accumulated Y i w ≤ r*n) →
      ∑ w ∈ F, P.weight i w ≤ C * P.eigen.root^n * Real.exp (-c*n) := by
  obtain ⟨s,hs,hs0⟩ := ((P.tilt_left Y o hr).and self_mem_nhdsWithin).exists
  let c := P.pressure Y 0 - (P.pressure Y (-s) + s*r)
  refine ⟨_, c, (P.tilt Y (-s)).distortion_ge, sub_pos.mpr hs,?_⟩
  intro i n F hF hB
  refine (P.service_bound Y s _ (show 0 < s from hs0).le i n F hF hB).trans_eq ?_
  rw [show s * (r * n) + n * P.pressure Y (-s) = n * P.pressure Y 0 + -c * n from
     by unfold c; ring,Real.exp_add,Real.exp_nat_mul,pressure_zero,
     Real.exp_log P.eigen.pos,mul_assoc]

theorem normalized_loss (Q : Markov.Law S A) (hm : 0 < Q.mean o (Q.row Y)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      Real.exp ((ofLaw Q).pressure Y (-s)) < 1 ∧
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ (B : ℝ) (i : S) (n : ℕ) (F : Finset (List A)),
        (∀ w ∈ F, List.length w = n) →
        (∀ w ∈ F, 0 < Q.weightPath i w → Q.accumulated Y i w ≤ B) →
        ∑ w ∈ F, Q.weightPath i w ≤ C * Real.exp (s*B + n * (ofLaw Q).pressure Y (-s)) := by
  filter_upwards [(ofLaw Q).tilt_left Y o (r := 0) (by rwa [localMean_ofLaw]),
    self_mem_nhdsWithin] with s hs hs0
  rw [mul_zero,add_zero,pressure_ofLaw_zero] at hs
  refine ⟨Real.exp_lt_one_iff.mpr hs,_,((ofLaw Q).tilt Y (-s)).distortion_ge,?_⟩
  intro B i n F hF hB
  simpa only [weight_ofLaw] using (ofLaw Q).service_bound Y s B
    (show 0 < s from hs0).le i n F hF (by simpa only [weight_ofLaw,law_ofLaw] using hB)

end RenewableSelfRevision.Perron.Block
