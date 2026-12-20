import RenewableSelfRevision.Probe.Mesh
import RenewableSelfRevision.Probe.Uniform
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set LogConcave 
open scoped NNReal Classical
variable {ι J E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : ι → E →L[ℝ] ℝ) {τ : ℝ} {x y : ι → ℝ}

def copies (i : ι ⊕ ι) := Sum.elim ℓ ℓ i

theorem test_section {w : C(ℝ≥0,E)} (hw : w 0 = 0) (hx : 0 ≤ x) :
    restrictPath τ w ∈ shut ℓ τ x 1 ↔
      w ∈ continuousEvent (uses (copies ℓ)) (ceiling ι) τ x := by
  let X := ContinuousLinearMap.pi ℓ
  have he (t : Time τ) (j : ι) :
      reflectionAt x (project X τ (restrictPath τ w)) t j ≤ 1 ↔
        mixedPath x (uses (copies ℓ) w) t.val (.inl j) ≤ 1 ∧
        mixedPath x (uses (copies ℓ) w) t.val (.inr j) ≤ 1 := by
    rw [reflectionAt,Upper.prefix_range X hw,Upper.window_use X hw]
    have hb := path_values_bdd (uses_continuous (Upper.resources X) w) t.val j
    let r := uses (Upper.resources X) w t (.inr j)
    change reflected (x j) r _ ≤ 1 ↔ x j + r ≤ 1 ∧ reflected 0 r _ ≤ 1
    rw [reflected_le_iff hb,reflected_le_iff (path_values_bdd (uses_continuous (copies ℓ) w) t.val j)]
    exact ⟨fun h => ⟨h.1,(add_le_add_right (hx j) r).trans h.1,h.2⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  rw [test_iff]
  constructor
  · intro h t ht
    rintro (j|j)
    · exact ((he ⟨t,ht⟩ j).mp (h _ _)).1
    · exact ((he ⟨t,ht⟩ j).mp (h _ _)).2
  · intro h t j
    exact (he t j).mpr ⟨h _ t.property (.inl j),h _ t.property (.inr j)⟩

variable [Fintype J] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (D : (J → ℝ) →L[ℝ] E)

theorem mass_section (hx : 0 ≤ x) :
    response ℓ D τ x = sectionMass (copies ℓ) 0 D (ceiling ι) τ x := by
  have ha := (closed ℓ τ x 1).measurableSet
  have e : response ℓ D τ x = ∫ _ in shut ℓ τ x 1, (1:ℝ) ∂window D τ := by
    simp [response]
  rw [e,window,← integral_indicator ha,
    integral_map (restrictPath_measurable τ).aemeasurable
      (measurable_const.indicator ha).aestronglyMeasurable,sectionMass]
  refine integral_congr_ae ?_
  filter_upwards [starts_zero D] with w hw
  have h := test_section (τ:=τ) ℓ hw hx
  by_cases a : restrictPath τ w ∈ shut ℓ τ x 1
  · simp [Set.indicator_of_mem a,Set.indicator_of_mem (h.mp a),mark]
  · simp only [Set.indicator_of_notMem a,Set.indicator_of_notMem (mt h.mpr a)]

theorem anti (τ : ℝ) : Antitone (response ℓ D τ) := by
  intro x y h
  refine measureReal_mono ?_
  simpa using relax (τ:=τ) (y:=x) (x:=y) (b:=1) ℓ le_rfl (by simpa)

variable [CompleteSpace E]

theorem mass_pos (ht : 0 ≤ τ) (hx₀ : 0 ≤ x) (hx : ∀ j, x j < 1) :
    0 < response ℓ D τ x := by
  have h : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ j, x j + b < 1 := by
    rw [eventually_all]
    intro j
    exact ((continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const
      (show x j + (0:ℝ) < 1 by simpa using hx j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb,hb'⟩ := (h.and self_mem_nhdsWithin).exists
  have hb₀ : 0 < b := hb'
  let X := ContinuousLinearMap.pi ℓ
  have p := small_pos X D ht hb₀
  rw [zero_mass X D (Upper.dilate_closed box_geometry.compact.isClosed) ht] at p
  refine p.trans_le (measureReal_mono ?_)
  intro w hw
  rw [test_iff]
  intro t j
  have h1 := (closed_iff X hb₀ w).mp hw t j
  have h2 := (reflected_le_iff (prefix_bounded (project X τ w) t j)).mp h1
  apply (reflected_le_iff (prefix_bounded (project X τ w) t j)).mpr
  simp only [Pi.zero_apply,zero_add] at h2
  refine ⟨(add_le_add_left h2.1 (x j)).trans (hb j).le,fun a ha => ?_⟩
  exact (h2.2 _ ha).trans ((le_add_of_nonneg_left (hx₀ j)).trans (hb j).le)

def interiorStarts (ι : Type*) := {x : ι → ℝ | ∀ j, x j ∈ Ico (0:ℝ) 1}

omit [Fintype ι] in
theorem convex_starts : Convex ℝ (interiorStarts ι) := by
  intro x hx y hy a b ha hb he i
  exact convex_Ico (0:ℝ) 1 (hx i) (hy i) ha hb he

theorem concave (ht : 0 ≤ τ) :
    ConcaveOn ℝ (interiorStarts ι) fun x => Real.log (response ℓ D τ x) := by
  have he (x : ι → ℝ) (hx : x ∈ interiorStarts ι) :=
    mass_section (τ:=τ) ℓ D (x:=x) (fun j => (hx j).1)
  have hc := section_log (copies ℓ) D ht convex_starts (by
    intro x hx
    rw [← he x hx]
    exact mass_pos ℓ D ht (fun j => (hx j).1) (fun j => (hx j).2))
  refine ⟨convex_starts,?_⟩
  intro x hx y hy a b ha hb h
  simp only [he x hx,he y hy,he _ (convex_starts hx hy ha hb h)]
  exact hc.2 hx hy ha hb h

end RenewableSelfRevision.Probe
