import RenewableSelfRevision.LogConcave.Wiener
import RenewableSelfRevision.Upper.Bridge

/-! For a nonzero deficit we must bound both its displacement and every
excursion. Duplicate each coordinate, leaving its displacement unreflected
and unconstrained below. This gives linear upper tests on finite meshes. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open MeasureTheory Coefficient LogConcave Set
open scoped NNReal Classical
variable {ι J E : Type*} [Fintype ι] {T : ℝ}

def ceiling (ι : Type*) : Set (ι ⊕ ι → ℝ) := Iic 1

omit [Fintype ι] in
theorem clip_eq : mixedClip ⁻¹' ceiling ι = ceiling ι := by
  ext v
  constructor
  · intro h
    rintro (j|j)
    · exact h (.inl j)
    · exact (le_max_right _ _).trans (h (.inr j))
  · intro h
    rintro (j|j)
    · exact h (.inl j)
    · exact max_le zero_le_one (h (.inr j))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ι ⊕ ι → E →L[ℝ] ℝ)

theorem mesh_eq (u : ℕ → timeSet ι T) (hu : DenseRange u) (x : ι → ℝ) :
    continuousEvent (uses R) (ceiling ι) T x =
    ⋂ n, finiteEvent u (uses R) (ceiling ι) n x := by
  ext ω
  simp only [continuousEvent,mem_setOf_eq,mem_iInter,finiteEvent_iff]
  have hw := uses_continuous R ω
  constructor
  · intro h _ k _
    have hc := h _ (u k).property.1
    rintro (i|j)
    · exact hc (.inl i)
    · exact max_le zero_le_one (((reflected_bounds (path_values_bdd hw _ j) _ _).2 _
        ⟨_,(u k).property.2 j,rfl⟩).trans (hc (.inr j)))
  · intro h t ht
    let A : Set (timeSet ι T) :=
      {q | mixedClip (testVector x (uses R ω) q.val) ∈ ceiling ι}
    have hA : IsClosed A :=
      isClosed_Iic.preimage (mixedClip_continuous.comp ((testVector_continuous x hw).comp
        continuous_subtype_val))
    have hr : range u ⊆ A := by
      rintro _ ⟨k,rfl⟩
      exact h k k le_rfl
    obtain ⟨p,hp,_,he⟩ := realizing_times hw (uses_zero R ω) x ht
    rw [← he]
    exact (closure_minimal hr hA) (hu ⟨p,hp⟩)

variable [Fintype J] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (D : (J → ℝ) →L[ℝ] E)

theorem section_log (hT : 0 ≤ T)
    {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    (hp : ∀ x ∈ U, 0 < sectionMass R 0 D (ceiling ι) T x) :
    ConcaveOn ℝ U fun x => Real.log (sectionMass R 0 D (ceiling ι) T x) := by
  letI : Nonempty (timeSet ι T) :=
    ⟨⟨(0, fun _ => 0), ⟨le_rfl, hT⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩
  let u := TopologicalSpace.denseSeq (timeSet ι T)
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq _
  have hw := uses_measurable R
  let Z : E →L[ℝ] ℝ := 0
  have hc : IsClosed (ceiling ι) := isClosed_Iic
  have hz : (0 : ι ⊕ ι → ℝ) ∈ ceiling ι := fun _ => zero_le_one
  choose d m v hv using wiener_stack_law R Z D u
  unfold sectionMass at hp ⊢
  simp_rw [mesh_eq R u hu] at hp ⊢
  let G' (n : ℕ) := meshConstraint (ceiling ι) (tests ι ι n)
  have hc' (n : ℕ) : IsClosed (G' n) :=
    meshConstraint_closed hc _ (fun k => continuous_apply k)
  have cv (n : ℕ) : Convex ℝ (G' n) :=
    convex_iInter fun k => by
      rw [clip_eq]
      exact (convex_Iic _).linear_preimage _
  refine decreasing_gaussian_log_concave (exp_mark_integrable Z D T)
    (fun a => (Real.exp_pos (mark Z T a)).le)
    hU (finiteEvent u (uses R) (ceiling ι)) ?_
    (fun n y _ => finiteEvent_measurable u hw hc n y)
    G' (fun n => meshConstraint_nonempty hz _) cv hc'
    (fun n => List.ofFn fun i => (m n i, v n i)) (startLin ι ι) (fun _ => 0)
    (fun n y _ => ?_) hp
  · intro y _ i j hij ω hω
    exact (finiteEvent_iff _ _ _ _ _ _).mpr fun k hk =>
      (finiteEvent_iff _ _ _ _ _ _).mp hω k (hk.trans hij)
  · rw [add_zero]
    exact event_mass_of_driver_law (hc' n) _ (m n) (v n) _ _
      (stack_measurable u _ hw n) (mark_measurable Z T) (hv n)
end RenewableSelfRevision.Probe
