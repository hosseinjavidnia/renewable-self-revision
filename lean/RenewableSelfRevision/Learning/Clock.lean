import RenewableSelfRevision.Learning.ClockEstimate

open MeasureTheory Set Real Topology Filter
open scoped NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℝ≥0 m}

/-- A stopped finite calibration register M, with cumulative integrated
intensity C. Between two sufficiently close observation times a supported
trace has either no jump or one unit jump. The last field is the compensator
identity, tested on bounded predictable step functions. -/
structure Register (μ : Measure Ω) (F : Filtration ℝ≥0 m) where
  M : ℝ≥0 → Ω → ℝ
  C : ℝ≥0 → Ω → ℝ
  N : ℝ
  K : ℝ
  nonneg_K : 0 ≤ K
  cap : ∀ t ω, M t ω ≤ N
  M0 : ∀ ω, M 0 ω = 0
  C0 : ∀ ω, C 0 ω = 0
  monoM : Monotone M
  monoC : Monotone C
  drift : ∀ s t : ℝ≥0, s ≤ t → ∀ ω, C t ω - C s ω ≤ K * ((t:ℝ) - s)
  jump : ∀ t ω, ∃ d : ℝ, 0 < d ∧ ∀ u v : ℝ≥0, u ≤ v → v ≤ t → (v:ℝ) - u < d →
    M v ω - M u ω = 0 ∨ M v ω - M u ω = 1
  right : ∀ t ω, ContinuousWithinAt (fun u => M u ω) (Ici t) t
  am : Adapted F M
  ac : Adapted F C
  comp : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
    ∀ H : Ω → ℝ, Measurable[F s] H → (∃ B : ℝ, ∀ ω, |H ω| ≤ B) →
    ∫ ω in A, H ω * ((M t ω - M s ω) - (C t ω - C s ω)) ∂μ = 0

def logBet (R : Register μ F) (z : ℝ) (t : ℝ≥0) (ω : Ω) :=
  z * R.M t ω - (exp z - 1) * R.C t ω

def bet (R : Register μ F) (z : ℝ) (t : ℝ≥0) (ω : Ω) := exp (logBet R z t ω)

def betBound (R : Register μ F) (z : ℝ) (t : ℝ≥0) :=
  exp (|z| * R.N + |exp z - 1| * (R.K * (t:ℝ)))

theorem nonneg_M (R : Register μ F) (t : ℝ≥0) (ω : Ω) : 0 ≤ R.M t ω := by
  simpa [R.M0] using R.monoM (show (0:ℝ≥0) ≤ t from zero_le t) ω

theorem nonneg_C (R : Register μ F) (t : ℝ≥0) (ω : Ω) : 0 ≤ R.C t ω := by
  simpa [R.C0] using R.monoC (show (0:ℝ≥0) ≤ t from zero_le t) ω

theorem drift_bound (R : Register μ F) (t : ℝ≥0) (ω : Ω) :
    R.C t ω ≤ R.K * (t : ℝ) := by
  simpa [R.C0] using R.drift 0 t (zero_le t) ω

theorem bet_bounded (R : Register μ F) (z : ℝ) {s t : ℝ≥0} (hs : s ≤ t) (ω : Ω) :
    bet R z s ω ≤ betBound R z t := by
  apply exp_le_exp.mpr
  rw [logBet, sub_eq_add_neg, ← neg_mul]
  exact add_le_add
    (mul_le_mul (le_abs_self z) (R.cap _ _) (nonneg_M R s ω) (abs_nonneg _))
    (mul_le_mul (neg_le_abs _) ((R.monoC hs ω).trans (drift_bound R t ω))
      (nonneg_C R s ω) (abs_nonneg _))

theorem bet_adapted (R : Register μ F) (z : ℝ) : Adapted F (bet R z) := by
  intro i
  exact (((measurable_const.mul (R.am i).measurable).sub
    (measurable_const.mul (R.ac i).measurable)).exp).stronglyMeasurable

def cash (R : Register μ F) (z : ℝ) (s t : ℝ≥0) (ω : Ω) :=
  (exp z - 1) * bet R z s ω * ((R.M t ω - R.M s ω) - (R.C t ω - R.C s ω))

def earnings (R : Register μ F) (z : ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range (n+1), cash R z (mesh s t n i) (mesh s t n (i+1)) ω

def change (R : Register μ F) (ω : Ω) (s t : ℝ≥0) :=
  (R.M t ω - R.M s ω) + (R.C t ω - R.C s ω)

theorem change_nonneg (R : Register μ F) (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
    0 ≤ change R ω s t :=
  add_nonneg (sub_nonneg.mpr (R.monoM hst ω)) (sub_nonneg.mpr (R.monoC hst ω))

theorem change_sum (R : Register μ F) (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), change R ω (mesh s t n i) (mesh s t n (i+1)) = change R ω s t := by
  unfold change
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => R.M (mesh s t n i) ω),
    Finset.sum_range_sub (fun i => R.C (mesh s t n i) ω), mesh_start, mesh_end hst]


theorem mesh_between {s t : ℝ≥0} (hst : s ≤ t) (n i : ℕ) (hi : i ∈ Finset.range (n+1)) :
    s ≤ mesh s t n i ∧ mesh s t n i ≤ mesh s t n (i+1) ∧ mesh s t n (i+1) ≤ t := by
  refine ⟨?_, mesh_mono s t n (Nat.le_succ i), ?_⟩
  · simpa only [mesh_start] using mesh_mono s t n (Nat.zero_le i)
  · simpa only [mesh_end hst] using mesh_mono s t n (Nat.succ_le_of_lt (Finset.mem_range.mp hi))

theorem earnings_bound (R : Register μ F) (z : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (n : ℕ) (ω : Ω) : |earnings R z s t n ω| ≤
      |exp z - 1| * betBound R z t * (R.N + R.K * (t:ℝ)) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := |exp z - 1| * betBound R z t * change R ω s t)
  · rw [← change_sum R ω hst n, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨_, hb, hc⟩ := mesh_between hst n i hi
    exact variation_bound (sub_nonneg.mpr (R.monoM hb ω)) (sub_nonneg.mpr (R.monoC hb ω))
      (bet_bounded R z (hb.trans hc) ω)
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (exp_pos _).le)
    unfold change
    linarith [nonneg_M R s ω, nonneg_C R s ω, R.cap t ω, drift_bound R t ω]

theorem earnings_converge (R : Register μ F) (z : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) :
    Tendsto (fun n => earnings R z s t n ω) atTop (𝓝 (bet R z t ω - bet R z s ω)) := by
  let a := exp z - 1
  let D := |a| * (|z| + |a|) * betBound R z t
  let δ := fun n : ℕ => R.K * ((t-s : ℝ) / (n+1 : ℝ))
  have hd : 0 ≤ D := by unfold D betBound; positivity
  have he : Tendsto (fun n => D * δ n * change R ω s t) atTop (𝓝 0) := by
    simpa [δ] using ((((mesh_tends s t).const_mul R.K).const_mul D).mul_const (change R ω s t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  obtain ⟨d,hd0,hjump⟩ := R.jump t ω
  filter_upwards [(mesh_tends s t).eventually (gt_mem_nhds hd0)] with n hn
  rw [norm_sub_rev, Real.norm_eq_abs]
  have hb : ∑ i ∈ Finset.range (n+1), (bet R z (mesh s t n (i+1)) ω -
      bet R z (mesh s t n i) ω) = bet R z t ω - bet R z s ω := by
    rw [Finset.sum_range_sub (fun i => bet R z (mesh s t n i) ω), mesh_start, mesh_end hst]
  rw [← hb, earnings, ← Finset.sum_sub_distrib,
    ← change_sum R ω hst n, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨_, h1, h2⟩ := mesh_between hst n i hi
  have he' := mesh_diff hst n i
  have hq := (R.drift _ _ h1 ω).trans (mul_le_mul_of_nonneg_left he'.le R.nonneg_K)
  have hj := hjump _ _ h1 h2 (he'.trans_lt hn)
  apply (single_jump_abs (a := a) rfl (x := logBet R z (mesh s t n i) ω)
    (y := logBet R z (mesh s t n (i+1)) ω) ?_ hj (sub_nonneg.mpr (R.monoC h1 ω))
    (bet_bounded R z (h1.trans h2) ω) (bet_bounded R z h2 ω)).trans
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hd) (change_nonneg R ω h1)
  · unfold logBet a
    ring


variable [IsFiniteMeasure μ]

theorem bet_integrable (R : Register μ F) (z : ℝ) (t : ℝ≥0) : Integrable (bet R z t) μ := by
  refine Integrable.of_bound ((bet_adapted R z t).mono (F.le t)).aestronglyMeasurable
    (betBound R z t) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, bet, abs_exp]
  exact bet_bounded R z le_rfl ω

theorem cash_integrable (R : Register μ F) (z : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (cash R z s t) μ := by
  have hm : Measurable (cash R z s t) :=
    (measurable_const.mul ((bet_adapted R z s).measurable.mono (F.le s) le_rfl)).mul
      ((((R.am t).measurable.mono (F.le t) le_rfl).sub
        ((R.am s).measurable.mono (F.le s) le_rfl)).sub
        (((R.ac t).measurable.mono (F.le t) le_rfl).sub
          ((R.ac s).measurable.mono (F.le s) le_rfl)))
  refine Integrable.of_bound hm.aestronglyMeasurable
    (|exp z - 1| * betBound R z t * (R.N + R.K * (t:ℝ))) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  simpa only [earnings, zero_add, Finset.sum_range_one, mesh_start, mesh_end hst] using
    earnings_bound R z hst 0 ω

theorem earnings_integrable (R : Register μ F) (z : ℝ) (s t : ℝ≥0) (n : ℕ) :
    Integrable (earnings R z s t n) μ :=
  integrable_finset_sum _ fun i _ => cash_integrable R z (mesh_mono s t n (Nat.le_succ i))

theorem earnings_zero (R : Register μ F) (z : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) (n : ℕ) :
    ∫ ω in A, earnings R z s t n ω ∂μ = 0 := by
  unfold earnings
  rw [integral_finset_sum]
  · refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hl, hm, _⟩ := mesh_between hst n i hi
    refine R.comp _ _ hm A (F.mono hl _ hA) _ (measurable_const.mul
      (bet_adapted R z _).measurable) ⟨|exp z - 1| * betBound R z t, fun ω => ?_⟩
    rw [abs_mul, bet, abs_exp]
    exact mul_le_mul_of_nonneg_left (bet_bounded R z
      (hm.trans (mesh_between hst n i hi).2.2) ω) (abs_nonneg _)
  · exact fun i _ => (cash_integrable R z (mesh_mono s t n (Nat.le_succ i))).integrableOn

theorem integrated_bet (R : Register μ F) (z : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    ∫ ω in A, bet R z t ω ∂μ = ∫ ω in A, bet R z s ω ∂μ := by
  have hh := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
    (F := earnings R z s t) (f := fun ω => bet R z t ω - bet R z s ω)
    (fun _ => |exp z - 1| * betBound R z t * (R.N + R.K * (t:ℝ)))
    (fun n => (earnings_integrable R z s t n).integrableOn.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact earnings_bound R z hst n ω)
    (Eventually.of_forall (earnings_converge R z hst))
  rw [integral_sub (bet_integrable R z t).integrableOn
    (bet_integrable R z s).integrableOn] at hh
  simp_rw [earnings_zero R z hst hA] at hh
  exact sub_eq_zero.mp (tendsto_nhds_unique hh tendsto_const_nhds)

theorem register_martingale (R : Register μ F) (z : ℝ) : Martingale (bet R z) F μ := by
  rw [martingale_iff]
  constructor
  · have hh : Submartingale (-(bet R z)) F μ := by
      refine submartingale_of_setIntegral_le (bet_adapted R z).neg
        (fun i => (bet_integrable R z i).neg) ?_
      intro i j hij A hA
      simp only [Pi.neg_apply, integral_neg, integrated_bet R z hij hA]
      exact le_rfl
    simpa using hh.neg
  exact submartingale_of_setIntegral_le (bet_adapted R z) (bet_integrable R z)
    fun _ _ hst _ hA => (integrated_bet R z hst hA).symm.le

end RenewableSelfRevision.Learning
