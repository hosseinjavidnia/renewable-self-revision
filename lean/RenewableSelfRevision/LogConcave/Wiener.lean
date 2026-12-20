import RenewableSelfRevision.LogConcave.WienerDriver

/-!
# Weighted log concavity for the constructed Wiener measure

The covariance map L and observation functionals R and Z need not be injective.
The process is centered at its own starting point, so all pathwise identities hold
even on the null set of continuous paths that do not start at zero.
-/

namespace RenewableSelfRevision.LogConcave
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Wiener RenewableSelfRevision.Coefficient
open scoped NNReal

variable {ι E I F : Type*} [Fintype ι] [Fintype I] [Fintype F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ)

noncomputable def uses (w : C(ℝ≥0, E)) (t : ℝ) (i : I ⊕ F) : ℝ :=
  R i (w t.toNNReal - w 0)

noncomputable def mark (T : ℝ) (w : C(ℝ≥0, E)) : ℝ :=
  Z (w T.toNNReal - w 0)

omit [Fintype I] [Fintype F] in
theorem uses_continuous (w : C(ℝ≥0, E)) : Continuous (uses R w) :=
  continuous_pi fun i =>
    (R i).continuous.comp ((w.continuous.comp continuous_real_toNNReal).sub continuous_const)

omit [Fintype I] [Fintype F] in
theorem uses_zero (w : C(ℝ≥0, E)) : uses R w 0 = 0 := by
  ext i
  simp [uses]

abbrev Times (F : Type*) (n : ℕ) := Option (Fin (n + 1) × Option F)

noncomputable def observationTimes {T : ℝ} (u : ℕ → timeSet F T) (n : ℕ) :
    Times F n → ℝ≥0
  | none => T.toNNReal
  | some (k, none) => (u k.val).val.1.toNNReal
  | some (k, some j) => ((u k.val).val.2 j).toNNReal

noncomputable def observationMap (n : ℕ) :
    (Times F n → E) →L[ℝ] Stack I F n × ℝ :=
  let now (k : Fin (n+1)) : (Times F n → E) →L[ℝ] E :=
    ContinuousLinearMap.proj (some (k, none))
  let earlier (k : Fin (n+1)) (j : F) : (Times F n → E) →L[ℝ] E :=
    ContinuousLinearMap.proj (some (k, some j))
  let obs (k : Fin (n+1)) : (I ⊕ F) → (Times F n → E) →L[ℝ] ℝ
    | .inl i => (R (.inl i)).comp (now k)
    | .inr j => (R (.inr j)).comp (now k) - (R (.inr j)).comp (earlier k j)
  (ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi (obs k)).prod
    (Z.comp (ContinuousLinearMap.proj none))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (L : (ι → ℝ) →L[ℝ] E)

theorem wiener_stack_law {T : ℝ} (u : ℕ → timeSet F T) (n : ℕ) :
    ∃ d : ℕ, ∃ (m : Fin d → ℝ) (v : Fin d → Stack I F n),
      (law L).map (fun ω => (stack u (uses R) n ω, mark Z T ω)) = driverLaw m v := by
  have he : (fun ω => (stack u (uses R) n ω, mark Z T ω)) =
      (fun ω : C(ℝ≥0,E) => observationMap R Z n
        (fun j => ω (observationTimes u n j) - ω 0)) := by
    funext w
    apply Prod.ext
    · ext k i
      cases i <;> simp [stack, testVector, uses, observationMap, observationTimes]
    · rfl
  rw [he]
  exact priced_samples_law L _ _

omit [Fintype I] [Fintype F] in
theorem uses_measurable (t : ℝ) (i : I ⊕ F) :
    Measurable (fun ω => uses R ω t i) :=
  (R i).continuous.measurable.comp ((eval_measurable _).sub (eval_measurable _))

theorem mark_measurable (T : ℝ) : Measurable (mark Z T) :=
  Z.continuous.measurable.comp ((eval_measurable _).sub (eval_measurable _))

theorem exp_mark_integrable (T : ℝ) : Integrable (fun ω => Real.exp (mark Z T ω)) (law L) := by
  classical
  have hm := increment_projection L Z (zero_le T.toNNReal)
  have he : Integrable Real.exp ((law L).map (mark Z T)) := by
    rw [show (law L).map (mark Z T) = _ from hm.map_eq]
    simpa using (integrable_exp_mul_gaussianReal (μ := 0)
      (v := (T.toNNReal - 0) * energy L Z) 1)
  exact he.comp_measurable (mark_measurable Z T)

noncomputable def sectionMass (G : Set (I ⊕ F → ℝ)) (T : ℝ) (y : I → ℝ) : ℝ :=
  ∫ ω, (continuousEvent (uses R) G T y).indicator
    (fun p => Real.exp (mark Z T p)) ω ∂law L

/-- Prékopa conclusion for the exact continuous reflected section with a terminal price,
on any convex set of strictly positive masses. -/
theorem wiener_log_concave {T : ℝ} (hT : 0 ≤ T)
    {G : Set (I ⊕ F → ℝ)} (hG : Convex ℝ G) (hc : IsClosed G) (hd : Downward G)
    (hn : ∀ g ∈ G, 0 ≤ g) (hzero : 0 ∈ G)
    {D : Set (I → ℝ)} (hD : Convex ℝ D)
    (hp : ∀ y ∈ D, 0 < sectionMass R Z L G T y) :
    ConcaveOn ℝ D fun y => Real.log (sectionMass R Z L G T y) := by
  letI : Nonempty (timeSet F T) :=
    ⟨⟨(0, fun _ => 0), ⟨le_rfl, hT⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩
  let u := TopologicalSpace.denseSeq (timeSet F T)
  exact reflected_mass_log_concave (law L) (uses R) (mark Z T) (uses_continuous R)
    (uses_zero R) (uses_measurable R) (mark_measurable Z T) (exp_mark_integrable Z L T)
    u (TopologicalSpace.denseRange_denseSeq _) (wiener_stack_law R Z L u)
    hG hc hd hn hzero hD hp

end RenewableSelfRevision.LogConcave
