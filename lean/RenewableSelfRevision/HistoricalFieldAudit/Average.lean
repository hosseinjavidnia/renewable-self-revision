import RenewableSelfRevision.HistoricalFieldAudit.Variance

/-! Every-start occupation law from a bounded measurable observable and decorrelation. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory Filter Set Topology Real
open HistoricalDynamics.Fields

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {F : A → ℝ → ℝ}

def occupation (F : A → ℝ → ℝ) (x : A) (t : ℝ) := ∫ u in Ioc 0 t, F x u

theorem section_test (h : Test (Function.uncurry F)) (x : A) : Test (F x) :=
  ⟨h.1.comp (measurable_const.prodMk measurable_id),fun t => h.2 (x,t)⟩

theorem occupation_monotone (h : Test (Function.uncurry F)) (x : A) :
    Monotone (occupation F x) := by
  intro s t hst
  exact setIntegral_mono_set ((section_test h x).int _)
    (Eventually.of_forall fun u => ((section_test h x).2 u).1)
    (Eventually.of_forall fun _ hu => Ioc_subset_Ioc_right hst hu)

theorem occupation_range (h : Test (Function.uncurry F)) {T : ℝ} (ht : 0 ≤ T) (x : A) :
    occupation F x T ∈ Icc 0 T := by
  have hh := section_test h x
  refine ⟨integral_nonneg (fun t => (hh.2 t).1),?_⟩
  have he := integral_mono (hh.int (volume.restrict (Ioc 0 T))) (integrable_const 1)
    (fun t => (hh.2 t).2)
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht,smul_eq_mul,mul_one] at he
  exact he

theorem deviation_int (h : Test (Function.uncurry F)) (μ : Measure A) [IsProbabilityMeasure μ]
    {L : ℝ} (hl : L ∈ Icc 0 1) (n : ℕ) :
    Integrable (deviation (occupation F) L n) μ := by
  have hm : Measurable (fun x => occupation F x ((n:ℝ)^2)) :=
    h.1.stronglyMeasurable.integral_prod_right.measurable
  refine (integrable_const 1).mono' (show Measurable (deviation (occupation F) L n) from
    ((hm.div_const _).sub measurable_const).pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have he := occupation_range h (sq_nonneg (n:ℝ)) x
  have h1 := div_le_of_le_mul₀ (sq_nonneg (n:ℝ)) zero_le_one
    (show occupation F x ((n:ℝ)^2) ≤ 1 * (n:ℝ)^2 by simpa using he.2)
  have h0 := div_nonneg he.1 (sq_nonneg (n:ℝ))
  rw [Real.norm_eq_abs,deviation,abs_of_nonneg (sq_nonneg _)]
  nlinarith [hl.1,hl.2]

theorem occupation_limit (h : Test (Function.uncurry F)) {C a L : ℝ}
    (hc : 0 ≤ C) (ha : 0 < a) (hl : L ∈ Icc 0 1)
    (hd : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (∫ x, (F x s-L)*(F x t-L) ∂μ) ≤ C * exp (-a*(t-s))) :
    ∀ᵐ x ∂μ, Tendsto (fun t => occupation F x t / t) atTop (𝓝 L) := by
  apply average (occupation F) (Eventually.of_forall (occupation_monotone h))
    (C:=C*(2/a)) (deviation_int h μ hl)
  intro n hn
  let T := (n:ℝ)^2
  have ht : 0 < T := by unfold T; positivity
  let G (x : A) (t : ℝ) := F x t - L
  have hm : Measurable (Function.uncurry G) := h.1.sub measurable_const
  have hb (x : A) (t : ℝ) : |G x t| ≤ 1 := by
    have hh := (section_test h x).2 t
    unfold G
    rw [abs_le]
    constructor <;> linarith [hl.1,hl.2,hh.1,hh.2]
  have hv := variance_bound hm hb hc ha ht.le hd
  have e (x : A) : deviation (occupation F) L n x = (∫ t in Ioc 0 T, G x t)^2 / T^2 := by
    unfold G
    rw [integral_sub ((section_test h x).int _) (integrable_const _),
      setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht.le,smul_eq_mul]
    change (occupation F x T / T - L)^2 = (occupation F x T - T * L)^2 / T^2
    field_simp
  simp_rw [e,integral_div]
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans (le_of_eq ?_)
  change T * _ / T^2 = _ / T
  field_simp

end RenewableSelfRevision.HistoricalFieldAudit
