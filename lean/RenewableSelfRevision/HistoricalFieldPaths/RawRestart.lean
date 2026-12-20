import RenewableSelfRevision.HistoricalFieldPaths.Raw

/-! S12.146 Markov law on phase and raw log ligand profile, even when
conditioning on the larger past of phases, background and amplitudes. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Visible
open HistoricalFieldAudit
variable {K I ι : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
    (P : Heat K) (β : ℝ) (g : Profile K) (m : ι → Mode) (φ : ι → Profile K)

variable [SecondCountableTopology K] [T2Space K]
    [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I] [Fintype I]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (C : Channels I) (c : I → ι → ℝ)

theorem zero (v : V I K) : raw P β g m φ μ hk C c 0 v = Measure.dirac v := by
  rw [raw,Kernel.comap_apply,Kernel.map_apply _ (see_cont φ).measurable,
    full,Channels.initial,Measure.map_dirac (see_cont φ).measurable,inverse]

variable (h : ∀ j, P.Generator (φ j) ((-((m j).a-β)) • φ j))
include h

theorem compose {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    raw P β g m φ μ hk C c (t+s) =
      raw P β g m φ μ hk C c t ∘ₖ raw P β g m φ μ hk C c s := by
  have hp := (see_cont (I:=I) φ).measurable
  have he := quotient P β g m φ μ hk C c h
  ext v A hA
  have hm := (raw P β g m φ μ hk C c t).measurable_coe hA
  rw [← inverse φ v,he _ (add_nonneg ht hs),Measure.map_apply hp hA,
    full,Channels.compose _ _ _ _ _ hs ht,Kernel.comp_apply' _ _ _ (hp hA),
    Kernel.comp_apply' _ _ _ hA,he _ hs,lintegral_map hm hp]
  exact lintegral_congr_ae (Eventually.of_forall fun y => by
    dsimp only
    rw [he _ ht,Measure.map_apply hp hA])

theorem restart (x : E I K ι) (u : ℝ) (hu : 0 ≤ u)
    {τ : Construction.Ω I (Profile K) ι → ℝ} {A : Set (Construction.Ω I (Profile K) ι)}
    (ht : Measurable τ) (hp : ∀ ω, 0 ≤ τ ω)
    (ha : Stopping.AtTime (Sample.filtration _) τ A) :
    ((law P β g m φ μ hk C c x).restrict A).map (fun z => see φ (Sample.X z (τ z+u))) =
      ((law P β g m φ μ hk C c x).restrict A).bind
        (fun z => raw P β g m φ μ hk C c u (see φ (Sample.X z (τ z)))) := by
  have hz := (see_cont (I:=I) φ).measurable
  have hm (t : Construction.Ω I (Profile K) ι → ℝ) (h : Measurable t) :
      Measurable (fun z => Sample.X z (t z)) :=
    Sample.sample_meas.comp (measurable_id.prodMk h)
  have he := Construction.restart C (gate φ μ hk) (P.background β g) m c x u hu ht hp ha
  have hb := (full P β g m φ μ hk C c u).measurable.comp (hm _ ht)
  have hv := (raw P β g m φ μ hk C c u).measurable.comp (hz.comp (hm _ ht))
  simp only [Function.comp_def,full] at hb hv
  refine Eq.trans (Measure.map_map hz (hm _ (ht.add_const u))).symm ?_
  rw [he]
  ext B hB
  rw [Measure.map_apply hz hB,Measure.bind_apply (hz hB) hb.aemeasurable,
    Measure.bind_apply hB hv.aemeasurable]
  exact lintegral_congr_ae (Eventually.of_forall fun z => by
    dsimp only
    rw [quotient P β g m φ μ hk C c h _ hu,Measure.map_apply hz hB])

end Visible

end RenewableSelfRevision.HistoricalFieldPaths
