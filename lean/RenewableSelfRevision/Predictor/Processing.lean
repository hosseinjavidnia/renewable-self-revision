import RenewableSelfRevision.Predictor.Variational

noncomputable section
namespace RenewableSelfRevision.Predictor
open Real MeasureTheory InformationTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable (K : Kernel X Y) [IsMarkovKernel K]

omit [IsFiniteMeasure μ] [IsMarkovKernel K] in
theorem comp_integral {f : Y → ℝ} (hf : Integrable f (K ∘ₘ μ)) :
    Integrable (fun x => ∫ y, f y ∂K x) μ ∧
    (∫ y, f y ∂(K ∘ₘ μ)) = ∫ x, ∫ y, f y ∂K x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ⟨hf.integral_comp,Kernel.integral_comp hf⟩

theorem row_upper {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {f : Y → ℝ} (hf : Integrable f ρ) (he : Integrable (fun y => exp (f y)) ρ)
    {d : ℝ} (hd : 0 ≤ d) :
    d • (∫ y, f y ∂ρ) + 1 - (∫ y, exp (f y) ∂ρ) ≤ klFun d := by
  have hh := integral_mono (((hf.smul d).add (integrable_const (1:ℝ))).sub he)
    (integrable_const (klFun d)) (fun y => test_le hd (f y))
  rw [integral_sub' _ he,integral_add' (hf.smul d) (integrable_const _),
    integral_const,integral_const] at hh
  · simpa only [Pi.smul_apply,integral_smul,measureReal_univ_eq_one,one_smul] using hh
  · exact (hf.smul d).add (integrable_const _)

theorem process_kl : klDiv (K ∘ₘ μ) (K ∘ₘ ν) ≤ klDiv μ ν := by
  by_cases hh : klDiv μ ν = ∞
  · rw [hh];exact le_top
  obtain ⟨hac,hi⟩ := klDiv_ne_top_iff.mp hh
  have hk : K ∘ₘ μ ≪ K ∘ₘ ν := hac.comp (Eventually.of_forall fun _ =>
    Measure.AbsolutelyContinuous.rfl)
  refine variational_kl hk ?_
  intro f a hf h
  obtain ⟨ha,ha'⟩ := comp_integral (μ:=μ) K ((bounded_test hf h).1)
  obtain ⟨hb,hb'⟩ := comp_integral (μ:=ν) K ((bounded_test hf h).2)
  have hc := (integrable_rnDeriv_smul_iff hac).mpr ha
  have he := integral_mono ((hc.add (integrable_const (1:ℝ))).sub hb)
    ((integrable_klFun_rnDeriv_iff hac).mpr hi)
    (fun x => row_upper ((bounded_test (μ:=K x) hf h).1)
      ((bounded_test (μ:=K x) hf h).2) ENNReal.toReal_nonneg)
  rw [integral_sub' (hc.add (integrable_const _)) hb,
    integral_add' hc (integrable_const _),integral_rnDeriv_smul hac,integral_const,
    smul_eq_mul,mul_one] at he
  rw [ha',hb',measureReal_def,Measure.comp_apply_univ,klDiv_eq_integral_klFun,
    if_pos ⟨hac,hi⟩]
  exact ENNReal.ofReal_le_ofReal he


variable {E : Type*} [MeasurableSpace E]

def info (μ : Measure (E × X)) := klDiv μ (μ.fst.prod μ.snd)

def processed (μ : Measure (E × X)) := (Kernel.id ∥ₖ K) ∘ₘ μ

variable (ρ : Measure (E × X)) [IsFiniteMeasure ρ]

omit [IsFiniteMeasure ρ] in
theorem processed_fst : (processed K ρ).fst = ρ.fst := by
  ext s hs
  rw [Measure.fst_apply hs,processed,Measure.bind_apply (measurable_fst hs)
    (Kernel.aemeasurable _)]
  rw [show (Prod.fst ⁻¹' s : Set (E × Y)) = s ×ˢ univ by ext; simp]
  simp only [Kernel.parallelComp_apply_prod,Kernel.id_apply,measure_univ,mul_one,
    Measure.dirac_apply' _ hs]
  rw [Measure.fst_apply hs,←lintegral_indicator_one (measurable_fst hs)]
  rfl

omit [IsFiniteMeasure ρ] in
theorem processed_snd : (processed K ρ).snd = K ∘ₘ ρ.snd := by
  ext s hs
  rw [Measure.snd_apply hs,processed,Measure.bind_apply (measurable_snd hs)
    (Kernel.aemeasurable _),Measure.bind_apply hs (Kernel.aemeasurable _),Measure.snd,
    lintegral_map (Kernel.measurable_coe K hs) measurable_snd]
  rw [show (Prod.snd ⁻¹' s : Set (E × Y)) = univ ×ˢ s by ext; simp]
  simp only [Kernel.parallelComp_apply_prod,measure_univ,one_mul]

theorem independent_product (α : Measure E) [IsFiniteMeasure α]
    (β : Measure X) [IsFiniteMeasure β] :
    processed K (α.prod β) = α.prod (K ∘ₘ β) := by
  rw [processed,Measure.comp_eq_comp_const_apply,←Kernel.prod_const,
    Kernel.parallelComp_comp_prod,Kernel.id_comp,Kernel.prod_apply,
    Kernel.const_apply,Measure.comp_eq_comp_const_apply]

theorem data_processing : info (processed K ρ) ≤ info ρ := by
  rw [info,processed_fst,processed_snd,←independent_product]
  exact process_kl (Kernel.id ∥ₖ K)

theorem no_information (h : info ρ = 0) : info (processed K ρ) = 0 :=
  nonpos_iff_eq_zero.mp ((data_processing K ρ).trans_eq h)


variable {Z : Type*} [MeasurableSpace Z] (N : Kernel X Z) [IsMarkovKernel N]
    {f : X × Z → Y}

def learned (hf : Measurable f) :=
  Kernel.deterministic f hf ∘ₖ (Kernel.id ×ₖ N)

theorem learned_row (hf : Measurable f) (x : X) :
    learned N hf x = (N x).map (fun z => f (x,z)) := by
  rw [learned,Kernel.deterministic_comp_eq_map,Kernel.map_apply _ hf,
    Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hf
      (show Measurable (Prod.mk x : Z → X × Z) from measurable_const.prodMk measurable_id)]
  rfl

theorem internal_information (hf : Measurable f) :
    info (processed (learned N hf) ρ) ≤ info ρ := by
  unfold learned
  exact data_processing _ _

end RenewableSelfRevision.Predictor

