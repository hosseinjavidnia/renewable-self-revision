import RenewableSelfRevision.Heat.Formula
import RenewableSelfRevision.Markov.Inner

/-! Simultaneous critical checks. Coordinate processes may be perfectly
dependent. All use the same path and clock, with no product of marginal
survival probabilities. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set
open scoped Classical
variable {ι J E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : ι → E →L[ℝ] ℝ) {τ : ℝ} {x y : ι → ℝ} {b c : ℝ}

def axis (j : ι) := ContinuousLinearMap.pi fun _ : Unit => ℓ j
def shut (τ : ℝ) (x : ι → ℝ) (b : ℝ) := ⋂ j, Heat.cap (axis ℓ j) τ (x j) b
def interiorTest (τ : ℝ) (x : ι → ℝ) (b : ℝ) := ⋂ j, Heat.loose (axis ℓ j) τ (x j) b

omit [Fintype ι] in
theorem closed (τ : ℝ) (x : ι → ℝ) (b : ℝ) : IsClosed (shut ℓ τ x b) :=
  isClosed_iInter fun _ => Heat.cap_closed .. 

theorem opened (τ : ℝ) (x : ι → ℝ) (b : ℝ) : IsOpen (interiorTest ℓ τ x b) :=
  isOpen_iInter_of_finite fun _ => Heat.loose_open ..

omit [Fintype ι] in
theorem inside (τ : ℝ) (x : ι → ℝ) (b : ℝ) :
    interiorTest ℓ τ x b ⊆ shut ℓ τ x b :=
  iInter_mono fun _ => Heat.loose_sub ..

omit [Fintype ι] in
theorem enlarge (h : b < c) : shut ℓ τ x b ⊆ interiorTest ℓ τ x c :=
  iInter_mono fun _ => Heat.cap_sub _ h

theorem test_iff (τ : ℝ) (x : ι → ℝ) (b : ℝ) (w : C(Time τ,E)) :
    w ∈ shut ℓ τ x b ↔
      ∀ t j, reflectionAt x (project (ContinuousLinearMap.pi ℓ) τ w) t j ≤ b := by
  rw [shut,mem_iInter]
  exact ⟨fun h t j => h j t,fun h j t => h t j⟩

theorem shut_eq (τ : ℝ) (x : ι → ℝ) :
    shut ℓ τ x 1 = project (ContinuousLinearMap.pi ℓ) τ ⁻¹' reflectedEvent τ (box ι) x := by
  ext w
  rw [test_iff]
  exact ⟨fun h t => ⟨fun j => reflected_nonneg (prefix_bounded _ t j)
    ⟨⟨t,Set.mem_Iic.mpr (le_refl t)⟩,rfl⟩ _, h t⟩,fun h t => (h t).2⟩

theorem relax {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ j, y j ≤ x j + δ) :
    shut ℓ τ x b ⊆ shut ℓ τ y (b+δ) := by
  intro w hw
  rw [test_iff] at *
  intro t j
  have hb := prefix_bounded (project (ContinuousLinearMap.pi ℓ) τ w) t j
  have h' := (reflected_le_iff hb).mp (hw t j)
  exact (reflected_le_iff hb).mpr ⟨by linarith [h j,h'.1],
    fun a ha => (h'.2 _ ha).trans (le_add_of_nonneg_right hd)⟩

variable [Fintype J] [DecidableEq J] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (D : (J → ℝ) →L[ℝ] E)

def response (τ : ℝ) (x : ι → ℝ) := (window D τ).real (shut ℓ τ x 1)
def fluctuates := ∀ j, 0 < RobinPass.variance (axis ℓ j) D

theorem response_ae (hv : fluctuates ℓ D) (ht : 0 < τ) (hx : x ∈ box ι) :
    interiorTest ℓ τ x 1 =ᶠ[ae (window D τ)] shut ℓ τ x 1 := by
  have h (j : ι) : Heat.loose (axis ℓ j) τ (x j) 1 =ᶠ[ae (window D τ)]
      Heat.cap (axis ℓ j) τ (x j) 1 := by
    refine ae_eq_of_subset_of_measure_ge (Heat.loose_sub ..) ?_
      (Heat.loose_open ..).measurableSet.nullMeasurableSet (measure_ne_top _ _)
    apply le_of_eq
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [Heat.cap_eq]
    exact (Heat.survival_eq _ _ (hv j) ht (hx.1 j) (hx.2 j)).trans
      (Heat.strict_eq _ _ (hv j) ht (hx.1 j) (hx.2 j)).symm
  filter_upwards [ae_all_iff.mpr h] with w hw
  apply propext
  change w ∈ interiorTest ℓ τ x 1 ↔ w ∈ shut ℓ τ x 1
  simp only [interiorTest,shut,mem_iInter]
  exact forall_congr' fun j => Iff.of_eq (hw j)

omit [Fintype ι] in
theorem wall (hv : fluctuates ℓ D) (ht : 0 < τ) (j : ι) (hx : x j = 1) :
    response ℓ D τ x = 0 := by
  unfold response
  apply le_antisymm _ measureReal_nonneg
  refine (measureReal_mono (iInter_subset (fun j => Heat.cap (axis ℓ j) τ (x j) 1) j)).trans ?_
  rw [hx,Heat.cap_eq]
  exact (Heat.at_wall _ _ (hv j) ht).le

end RenewableSelfRevision.Probe
