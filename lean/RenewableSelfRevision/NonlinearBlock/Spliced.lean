import RenewableSelfRevision.NonlinearBlock.Return

/-! On a contracted prefix followed by a single open tube, the entire
path passes strictly in the original region and the endpoint can begin
the next such path. The endpoint comparison is about the actual starting
deficit, not an artificially reset one. -/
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

variable {a : ℝ} (hb : LipschitzWith K b) (hu : Nonlinear.Nonexpansive b)
  (hg : Joint.Geometry G γ) (ha : 0 < a) (ha' : a < 1)
  (hd : 0 < d) (hs : 4*d ≤ (1-a)*γ) (ht : 0 ≤ T)

include hb hu hg ha ha' hd hs in
theorem part_one {w : Nonlinear.Path κ T} (hw : w ∈ live b (Upper.dilate a G) T 0)
    (hx : small d x) (t : Wiener.Time T) :
    (fun j => flow b x w t j + 3*d) ∈ G := by
  apply margin ha ha' hg (hw t)
  · exact fun j => add_nonneg (flow_nonneg x w hb t j) (by positivity)
  have he := (hu x 0 w hx.1 le_rfl).trans (near_box hd hx rfl)
  intro j
  have hh := (abs_le.mp (Nonlinear.coord
    ((ContinuousMap.dist_apply_le_dist t).trans he) j)).2
  linarith

def Closing (b : (κ → ℝ) → (κ → ℝ)) (d : ℝ) (v : Nonlinear.Path κ 1) :=
  ∀ y, 0 ≤ y → (∀ j, y j ≤ 1) →
    (∀ t j, flow b y v t j ≤ y j + d/4) ∧
    ∀ j, flow b y v (lastTime zero_le_one) j ≤ d/4

include hb hd in
theorem closing : ∃ (l : κ → ℝ) (r : ℝ), 0 < r ∧
    ∀ v, dist v (Wiener.segment l) < r → Closing b d v := by
  obtain ⟨l,hl⟩ := descent hb
  obtain ⟨r,hr,h⟩ := flow_near hb (show 0 < d/4 by positivity) 1
  refine ⟨l,r,hr,fun v hv y hy hu => ?_⟩
  have he := h v _ hv y
  obtain ⟨h1,h2⟩ := hl y hy hu
  refine ⟨fun t j => (he t j).trans (add_le_add_right (h1 t j) _),fun j => ?_⟩
  simpa [h2] using he (lastTime zero_le_one) j

include hb hu hg ha ha' hd hs ht in
theorem spliced (w v : FullPath κ)
    (hw : restrictPath T w ∈ live b (Upper.dilate a G) T 0)
    (hv : Closing b d (restrictPath 1 v)) :
    restrictPath (T+1) (splice T.toNNReal (w,v)) ∈
      interior {u | loopAt b G (add_nonneg ht zero_le_one) d d (d/2) u} := by
  apply loop_interior hb hg.down _ hd
  intro x hx
  let y := flow b x (restrictPath T w) (lastTime ht)
  have hy : 0 ≤ y := flow_nonneg x _ hb _
  have hA := part_one hb hu hg ha ha' hd hs hw hx
  have hB : (fun j => y j+3*d) ∈ G := hA (lastTime ht)
  have h1 : ∀ j, y j ≤ 1 := fun j =>
    (le_add_of_nonneg_right (by positivity : 0 ≤ 3*d)).trans (hg.cap _ hB j)
  obtain ⟨h2,h3⟩ := hv _ hy h1
  let G' := {p : κ → ℝ | (fun j => p j + 2*d) ∈ G}
  refine ⟨(splice_event x w v (G:=G') hb hx.1 ht zero_le_one).mpr ⟨?_,?_⟩,?_⟩
  · intro s
    apply hg.down _ (hA s)
    · exact fun j => add_nonneg (flow_nonneg x _ hb s j) (by positivity)
    · intro j; dsimp; linarith
  · intro s
    change (fun j => flow b y (restrictPath 1 v) s j+2*d) ∈ G
    apply hg.down _ hB
    · exact fun j => add_nonneg (flow_nonneg _ _ hb s j) (by positivity)
    · intro j; dsimp; linarith [h2 s j]
  · have he := flow_after x w v hb hx.1 ht zero_le_one (lastTime zero_le_one)
    rw [← he] at h3
    exact h3

end RenewableSelfRevision.NonlinearBlock
