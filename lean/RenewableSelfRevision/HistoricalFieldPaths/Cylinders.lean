import RenewableSelfRevision.HistoricalFieldPaths.Window

/-! Iterating the stopped-state law through ordered post-stop observations. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Future
open Sample HistoricalFieldClosure.Stopping
open scoped NNReal
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
variable {τ : Ω E → ℝ} {A : Set (Ω E)}

variable [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]

def Single (ν : E → Measure (Ω E)) (P : ℝ → Kernel E E) :=
  ∀ x u, 0 ≤ u → ∀ {τ : Ω E → ℝ} {A : Set (Ω E)}, Measurable τ → (∀ z, 0 ≤ τ z) →
    AtTime (filtration E) τ A →
      ((ν x).restrict A).map (fun z => X z (τ z+u)) =
        ((ν x).restrict A).bind (fun z => P u (X z (τ z)))

variable (ν : E → Measure (Ω E)) (P : ℝ → Kernel E E)
    (H : Single ν P)
include H

theorem step (x : E) (ht : Measurable τ) (hp : ∀ z, 0 ≤ τ z)
    (ha : AtTime (filtration E) τ A) {u : ℝ} (hu : 0 ≤ u)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in A, f (X z (τ z+u)) ∂ν x) = ∫⁻ z in A, ∫⁻ y, f y ∂P u (X z (τ z)) ∂ν x := by
  have hm : Measurable (fun z => X z (τ z+u)) :=
    sample_meas.comp (measurable_id.prodMk (ht.add_const _))
  have hk : Measurable (fun z => P u (X z (τ z))) :=
    (P u).measurable.comp (sample_meas.comp (measurable_id.prodMk ht))
  rw [← lintegral_map hf hm,H x u hu ht hp ha,Measure.lintegral_bind hk.aemeasurable hf.aemeasurable]

theorem finite (B : ℝ≥0 → Set E) (hb : ∀ u, MeasurableSet (B u))
    (s : Finset ℝ≥0) (v : ℝ≥0) (hv : ∀ u ∈ s, u ≤ v)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∃ g : E → ℝ≥0∞, Measurable g ∧ ∀ x {τ : Ω E → ℝ} {A : Set (Ω E)}, Measurable τ →
      (∀ z, 0 ≤ τ z) → AtTime (filtration E) τ A →
        (∫⁻ z in tests τ A s B, f (path τ z v) ∂ν x) =
          ∫⁻ z in A, g (X z (τ z)) ∂ν x := by
  induction s using Finset.induction_on_max generalizing v f with
  | h0 =>
    refine ⟨fun x => ∫⁻ y, f y ∂P v x,hf.lintegral_kernel,fun x _ _ ht hp ha => ?_⟩
    simpa [tests,path] using step ν P H x ht hp ha v.coe_nonneg hf
  | step u s hu ih =>
    let d := (v:ℝ)-u
    have hd : 0 ≤ d := sub_nonneg.mpr (hv u (Finset.mem_insert_self _ _))
    let k (y) := ∫⁻ w, f w ∂P d y
    have hk : Measurable k := hf.lintegral_kernel
    have hsu (i) (hi : i ∈ s) := (hu i hi).le
    obtain ⟨g,hg,h⟩ := ih u hsu (hk.indicator (hb u))
    refine ⟨g,hg,fun x τ A ht hp ha => ?_⟩
    have he := at_end hp ha (insert u s) B hb u (by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact le_rfl
      exact hsu _ hi)
    have hstep := step ν P H x (ht.add_const (u:ℝ))
      (fun z => add_nonneg (hp z) u.coe_nonneg) he hd hf
    have htime (z) : τ z + u + d = τ z+v := by unfold d;ring
    simp_rw [htime] at hstep
    refine hstep.trans (Eq.trans ?_ (h x ht hp ha))
    have hm : Measurable (fun z => X z (τ z+u)) :=
      sample_meas.comp (measurable_id.prodMk (ht.add_const _))
    have ha' : tests τ A (insert u s) B =
        ((fun z => X z (τ z+u)) ⁻¹' B u) ∩ tests τ A s B := by
      ext z
      simp only [tests,Finset.coe_insert,insert_pi,mem_inter_iff,mem_preimage,Function.eval,path]
      tauto
    rw [ha',← Measure.restrict_restrict (hm (hb _)),← lintegral_indicator (hm (hb _))]
    exact lintegral_congr_ae (Eventually.of_forall fun z => indicator_comp_right
      (g:=k) (fun z => X z (τ z+u)) (s:=B u))

end Future

end RenewableSelfRevision.HistoricalFieldPaths
