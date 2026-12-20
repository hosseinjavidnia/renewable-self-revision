import RenewableSelfRevision.HistoricalFieldPaths.Cylinders

/-! The restart identity gives the entire future law. Product-measurable
events include all countable observation grids and their limits. -/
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
variable (ν : E → Measure (Ω E)) (P : ℝ → Kernel E E)
    (H : Single ν P)
include H

variable [∀ x, IsProbabilityMeasure (ν x)]
    (hi : ∀ x, ∀ᵐ z ∂ν x, X z 0 = x)
include hi

theorem rectangle (x : E) (ht : Measurable τ) (hp : ∀ z, 0 ≤ τ z)
    (ha : AtTime (filtration E) τ A) (B : ℝ≥0 → Set E) (hb : ∀ u, MeasurableSet (B u))
    (s : Finset ℝ≥0) :
    (ν x).restrict A (path τ ⁻¹' (s : Set ℝ≥0).pi B) =
      ∫⁻ z in A, ν (X z (τ z)) (path 0 ⁻¹' (s : Set ℝ≥0).pi B) ∂ν x := by
  let v := s.sup id
  have hv : ∀ u ∈ s, u ≤ v := fun u hu => Finset.le_sup (f:=id) hu
  obtain ⟨g,hg,h⟩ := finite ν P H B hb s v hv (measurable_const (a:=(1:ℝ≥0∞)))
  have he (y) : ν y (path 0 ⁻¹' (s : Set ℝ≥0).pi B) = g y := by
    have hu : AtTime (filtration E) 0 univ := by
      intro t ht
      simp [ht]
    have e := h y measurable_const (fun _ => le_rfl) hu
    simp only [tests,univ_inter,lintegral_const,one_mul,Measure.restrict_apply_univ,
      Measure.restrict_univ] at e
    refine e.trans ?_
    have h₀ : (fun z => g (X z 0)) =ᵐ[ν y] (fun _ => g y) :=
      (hi y).mono fun _ hz => congrArg g hz
    rw [lintegral_congr_ae h₀]
    simp
  have hB := (path_meas ht) (MeasurableSet.pi s.countable_toSet (fun u _ => hb u))
  have e := h x ht hp ha
  simp only [tests,lintegral_const,one_mul,Measure.restrict_apply_univ] at e
  simp_rw [Measure.restrict_apply hB,inter_comm _ A,e,he]

theorem restart (hm : Measurable ν) (x : E) (ht : Measurable τ) (hp : ∀ z, 0 ≤ τ z)
    (ha : AtTime (filtration E) τ A) :
    ((ν x).restrict A).map (path τ) =
      (((ν x).restrict A).bind (fun z => ν (X z (τ z)))).map (path 0) := by
  have hm' : Measurable (fun z => ν (X z (τ z))) :=
    hm.comp (sample_meas.comp (measurable_id.prodMk ht))
  have h₀ : Measurable (path (E:=E) 0) := path_meas measurable_const
  refine Measure.ext_of_generateFrom_of_iUnion
    (squareCylinders fun _ : ℝ≥0 => {B : Set E | MeasurableSet B}) (fun _ => univ)
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ _ h _ g _ => MeasurableSet.inter h g)
      (fun _ => MeasurableSet.univ)) (iUnion_const univ) ?_ (fun _ => measure_ne_top _ _) ?_
  · exact fun _ => ⟨∅,fun _ => univ,fun _ _ => MeasurableSet.univ,by simp⟩
  rintro _ ⟨s,B,hB,rfl⟩
  have hb (u) : MeasurableSet (B u) := hB u (mem_univ _)
  have he := MeasurableSet.pi s.countable_toSet (fun u _ => hb u)
  rw [Measure.map_apply (path_meas ht) he,Measure.map_apply h₀ he,
    Measure.bind_apply (h₀ he) hm'.aemeasurable]
  exact rectangle ν P H hi x ht hp ha B hb s

end Future

end RenewableSelfRevision.HistoricalFieldPaths
