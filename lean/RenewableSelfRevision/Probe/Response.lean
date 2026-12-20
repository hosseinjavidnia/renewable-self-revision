import RenewableSelfRevision.Probe.Region
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set
open scoped Classical
variable {ι J E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : ι → E →L[ℝ] ℝ) {τ : ℝ} {x : ι → ℝ} {w : C(Time τ,E)}

theorem inside_near (h : w ∈ interiorTest ℓ τ x 1) :
    ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 (x,1), w ∈ interiorTest ℓ τ p.1 p.2 := by
  simp only [interiorTest,mem_iInter] at *
  rw [eventually_all]
  intro j
  obtain ⟨c,hc,hw⟩ := h j
  have hc' : Continuous (fun p : (ι → ℝ) × ℝ => c+|p.1 j-x j|) := by fun_prop
  have he := hc'.continuousAt.eventually_lt continuous_snd.continuousAt
    (x₀ := (x,1)) (by simpa using hc)
  filter_upwards [he] with p hp
  refine ⟨_,hp,fun t => ?_⟩
  let v := project (axis ℓ j) τ w
  have h0 := prefix_bounded v t ()
  have h1 := (reflected_le_iff h0).mp (hw t)
  exact (reflected_le_iff h0).mpr
    ⟨by linarith [h1.1,le_abs_self (p.1 j-x j)],
      fun a ha => (h1.2 a ha).trans (le_add_of_nonneg_right (abs_nonneg _))⟩

theorem outside_near (h : w ∉ shut ℓ τ x 1) :
    ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 (x,1), w ∉ shut ℓ τ p.1 p.2 := by
  simp only [shut,mem_iInter] at h
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨t,ht⟩ := not_forall.mp hj
  let v := project (axis ℓ j) τ w
  let y := reflectionAt x (project (ContinuousLinearMap.pi ℓ) τ w) t j
  have hh : 1 < y := lt_of_not_ge ht
  have hc : Continuous (fun p : (ι → ℝ) × ℝ => p.2+|x j-p.1 j|) := by fun_prop
  filter_upwards [(hc.tendsto (x,1)).eventually_lt_const
    (show 1+|x j-x j| < y by simpa using hh)] with p hp hw
  have h0 := prefix_bounded v t ()
  have h1 := (reflected_le_iff h0).mp (mem_iInter.mp hw j t)
  apply hp.not_ge
  exact (reflected_le_iff h0).mpr
    ⟨by change x j + v t () ≤ _; unfold v; linarith [h1.1,le_abs_self (x j-p.1 j)],
      fun a ha => (h1.2 a ha).trans (le_add_of_nonneg_right (abs_nonneg _))⟩

variable [Fintype J] [DecidableEq J] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (D : (J → ℝ) →L[ℝ] E)

theorem mass_cont (hv : fluctuates ℓ D) (ht : 0 < τ) (hx : x ∈ box ι)
    (event : (ι → ℝ) → ℝ → Set C(Time τ,E)) (hm : ∀ y b, MeasurableSet (event y b))
    (h1 : ∀ y b, interiorTest ℓ τ y b ⊆ event y b)
    (h2 : ∀ y b, event y b ⊆ shut ℓ τ y b) :
    Tendsto (fun p : (ι → ℝ) × ℝ => (window D τ).real (event p.1 p.2))
      (𝓝 (x,1)) (𝓝 (response ℓ D τ x)) := by
  let f (s : Set C(Time τ,E)) := s.indicator (fun _ => (1:ℝ))
  have eq (s : Set C(Time τ,E)) (hs : MeasurableSet s) :
      (window D τ).real s = ∫ w, f s w ∂window D τ := by
    unfold f
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  unfold response
  simp_rw [fun y b => eq _ (hm y b),eq _ (closed ℓ τ x 1).measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall (fun _ => aestronglyMeasurable_const.indicator (hm _ _))
  · refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
    unfold f Set.indicator
    split <;> simp
  · exact integrable_const _
  filter_upwards [response_ae ℓ D hv ht hx] with w hw
  refine tendsto_const_nhds.congr' ?_
  by_cases h : w ∈ shut ℓ τ x 1
  · have hi : w ∈ interiorTest ℓ τ x 1 := (Iff.of_eq hw).mpr h
    filter_upwards [inside_near ℓ hi] with p hp
    exact (Set.indicator_of_mem h _).trans (Set.indicator_of_mem (h1 _ _ hp) (fun _ => (1:ℝ))).symm
  filter_upwards [outside_near ℓ h] with p hp
  exact (Set.indicator_of_notMem h _).trans
    (Set.indicator_of_notMem (mt (fun he => h2 _ _ he) hp) _).symm

theorem response_continuous (hv : fluctuates ℓ D) (ht : 0 < τ) :
    ContinuousOn (response ℓ D τ) (box ι) := by
  intro x hx
  have h := mass_cont ℓ D hv ht hx (shut ℓ τ) (fun y b => (closed ..).measurableSet)
    (inside ℓ τ) (fun _ _ => Subset.refl _)
  exact (h.comp (continuousAt_id.prodMk_nhds continuousAt_const)).mono_left nhdsWithin_le_nhds

end RenewableSelfRevision.Probe
