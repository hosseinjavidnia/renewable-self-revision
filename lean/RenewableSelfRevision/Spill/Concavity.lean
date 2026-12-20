import RenewableSelfRevision.Spill.Tilt
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def sectionProb (T : ℝ) (g : E →L[ℝ] ℝ) :=
  ∫ w, (continuousEvent (tiltedUse X L g) (Upper.region G) T 0).indicator
    (fun p => exp (mark (0 : E →L[ℝ] ℝ) T p)) w ∂Wiener.law L

omit [CompleteSpace E] in
theorem log_concave (hd : Joint.Geometry G γ) (ht : 0 ≤ T)
    (hp : ∀ g, 0 < sectionProb X G L T g) :
    ConcaveOn ℝ univ fun g => log (sectionProb X G L T g) := by
  letI : Nonempty (timeSet κ T) :=
    ⟨⟨(0, fun _ => 0), ⟨le_rfl, ht⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩
  let u := TopologicalSpace.denseSeq (timeSet κ T)
  let R := Upper.resources X
  let Z : E →L[ℝ] ℝ := 0
  have he (g : E →L[ℝ] ℝ) :
      continuousEvent (tiltedUse X L g) (Upper.region G) T 0 =
      ⋂ n, finiteEvent u (tiltedUse X L g) (Upper.region G) n 0 :=
    continuousEvent_eq u (TopologicalSpace.denseRange_denseSeq _)
      (fun _ => uses_continuous R _) (fun _ => uses_zero R _)
      (Upper.region_down G hd.down) (Upper.region_nonneg G hd.nn)
      (Upper.region_closed G hd.compact.isClosed) _
  have hG : Convex ℝ (Upper.region G) := by
    intro x hx y hy a b ha hb hab
    exact hd.convex (show (fun j => x (.inr j)) ∈ G from hx)
      (show (fun j => y (.inr j)) ∈ G from hy) ha hb hab
  have hz : 0 ∈ Upper.region G := hd.down _ hd.box _ le_rfl (fun _ => hd.pos.le)
  choose d m v hv using wiener_stack_law R Z L u
  let G' (n : ℕ) := meshConstraint (Upper.region G) (tests Empty κ n)
  have hc' (n : ℕ) : IsClosed (G' n) :=
    meshConstraint_closed (Upper.region_closed G hd.compact.isClosed) _ (fun k => continuous_apply k)
  simp_rw [sectionProb,he] at hp ⊢
  refine decreasing_gaussian_log_concave (exp_mark_integrable Z L T)
    (fun w => (exp_pos (mark Z T w)).le) (convex_univ)
    (fun n g => finiteEvent u (tiltedUse X L g) (Upper.region G) n 0) ?_
    (fun n g _ => finiteEvent_measurable u (use_m X L g)
      (Upper.region_closed G hd.compact.isClosed) n 0)
    G' (fun n => meshConstraint_nonempty hz _)
    (fun n => meshConstraint_convex hG (Upper.region_down G hd.down)
      (Upper.region_nonneg G hd.nn) _) hc'
    (fun n => List.ofFn fun i => (m n i, v n i)) (move X L u) (fun _ => 0)
    (fun n g _ => ?_) (fun x _ => hp x)
  · intro y _ i j hij ω hω
    exact (finiteEvent_iff _ _ _ _ _ _).mpr fun k hk =>
      (finiteEvent_iff _ _ _ _ _ _).mp hω k (hk.trans hij)
  · simp only [finiteEvent,map_zero,zero_add,shifted,add_zero]
    exact event_mass_of_driver_law (hc' n) _ (m n) (v n) _ _ (stack_measurable u
      (uses R) (uses_measurable R) n) (mark_measurable Z T) (hv n)

end RenewableSelfRevision.Spill
