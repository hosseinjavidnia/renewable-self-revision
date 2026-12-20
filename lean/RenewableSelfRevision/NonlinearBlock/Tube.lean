import RenewableSelfRevision.NonlinearBlock.Spliced

/-! A bounded-price cost for the closing segment, with the very same
event for all prices and all lengths of the preceding segment. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

def projected (w : C(ℝ≥0,E)) : FullPath κ :=
  ⟨fun t => X (w t),X.continuous.comp w.continuous⟩

theorem joined {a : ℝ} (hb : LipschitzWith K b) (hu : Nonlinear.Nonexpansive b)
    (hg : Joint.Geometry G γ) (ha : 0 < a) (ha' : a < 1)
    (hd : 0 < d) (hs : 4*d ≤ (1-a)*γ) (ht : 0 ≤ T)
    (w v : C(ℝ≥0,E))
    (hw : project X T (restrictPath T w) ∈ live b (Upper.dilate a G) T 0)
    (hv : Closing b d (project X 1 (restrictPath 1 v))) :
    restrictPath (T+1) (splice T.toNNReal (w,v)) ∈
      returning X b G (add_nonneg ht zero_le_one) d := by
  have he : projected X (splice T.toNNReal (w,v)) =
      splice T.toNNReal (projected X w,projected X v) := by
    apply ContinuousMap.ext
    intro t
    exact map_add X _ _
  change restrictPath (T+1) (projected X (splice T.toNNReal (w,v))) ∈ interior {u | loopAt b G (add_nonneg ht zero_le_one) d d (d/2) u}
  rw [he]
  exact spliced hb hu hg ha ha' hd hs ht (projected X w) (projected X v) hw hv

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (L : (ι → ℝ) →L[ℝ] E)

theorem tube (hb : LipschitzWith K b) (hd : 0 < d) (hr : Function.Surjective (X.comp L)) :
    ∃ (A : Set C(ℝ≥0,E)) (M : ℝ), MeasurableSet A ∧ 0 < (law L).real A ∧ 0 < M ∧
      ∀ v ∈ A, Closing b d (project X 1 (restrictPath 1 v)) ∧ ‖v 1‖ ≤ M := by
  obtain ⟨l,r,h1,h2⟩ := closing hb hd
  obtain ⟨u,hu⟩ := hr l
  let w := Wiener.segment (L u)
  have he : project X 1 w = Wiener.segment l := by
    apply ContinuousMap.ext
    intro t
    change X (t.val • (L u)) = t.val • l
    rw [map_smul,← hu,ContinuousLinearMap.comp_apply]
  have hc := (project_continuous X 1).continuousAt (x:=w)
  obtain ⟨r',hr',h⟩ := Metric.continuousAt_iff.mp hc r h1
  let U := Metric.ball w r'
  refine ⟨restrictPath 1 ⁻¹' U,‖w‖+r',Metric.isOpen_ball.measurableSet.preimage
    (restrictPath_measurable 1),?_,by positivity,?_⟩
  · have hh := ball_pos L u hr'
    rwa [measureReal_def,window,Measure.map_apply (restrictPath_measurable 1)
      Metric.isOpen_ball.measurableSet] at hh
  intro v hv
  change dist (restrictPath 1 v) w < r' at hv
  refine ⟨h2 _ (by rw [← he]; exact h hv),?_⟩
  have hl := (norm_le_norm_add_norm_sub w (restrictPath 1 v)).trans
    (add_le_add le_rfl (show ‖w - restrictPath 1 v‖ ≤ r' by rw [← dist_eq_norm_sub,dist_comm]; exact hv.le))
  exact ((restrictPath 1 v).norm_coe_le_norm (lastTime zero_le_one)).trans hl

end RenewableSelfRevision.NonlinearBlock
