import RenewableSelfRevision.NonlinearBlock.Descent
import RenewableSelfRevision.Joint.Pressure
import RenewableSelfRevision.Upper.Dilate

/-! The open returning event carries the same small box of allowed starts
through every repetition. The guard may be required at all internal cuts. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Markov.Law Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

def small (d : ℝ) (x : κ → ℝ) := 0 ≤ x ∧ ∀ j, x j ≤ d

def loopAt (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ))
    (ht : 0 ≤ T) (d gap goal : ℝ) (w : Nonlinear.Path κ T) :=
  ∀ x, small d x →
    (∀ s, (fun j => flow b x w s j + gap) ∈ G) ∧
    ∀ j, flow b x w (lastTime ht) j ≤ goal

def returning (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (ht : 0 ≤ T) (d : ℝ) :=
  Wiener.project X T ⁻¹' interior {w | loopAt b G ht d d (d/2) w}

theorem op (ht : 0 ≤ T) : IsOpen (returning X b G ht d) :=
  isOpen_interior.preimage (project_continuous X T)

theorem flow_near (hb : LipschitzWith K b) (hd : 0 < d) (T : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (u w : Nonlinear.Path κ T), dist u w < r →
      ∀ x s j, flow b x u s j ≤ flow b x w s j + d := by
  let c := 2*Real.exp (Nonlinear.rate K*T)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨d/(c*4),by positivity,?_⟩
  intro u w hw x s j
  have hh : dist (flow b x u) (flow b x w) ≤ d := by
    refine (flow_dist x u hb x w).trans ?_
    rw [dist_self,zero_add,← mul_assoc]
    exact (lt_div_iff₀' (by positivity : 0 < c*4)).mp hw |>.le
  have he := Nonlinear.coord ((ContinuousMap.dist_apply_le_dist s).trans hh) j
  exact sub_le_iff_le_add'.mp (abs_le.mp he).2

theorem loop_interior (hb : LipschitzWith K b) (hg : Coefficient.Downward G)
    (ht : 0 ≤ T) (hd : 0 < d) (w : Nonlinear.Path κ T)
    (hw : loopAt b G ht d (2*d) (d/4) w) :
    w ∈ interior {u | loopAt b G ht d d (d/2) u} := by
  obtain ⟨r,hr,h⟩ := flow_near hb (show 0 < d/4 by positivity) T
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Metric.ball_mem_nhds w hr] with u hu
  intro x hx
  obtain ⟨h1,h2⟩ := hw x hx
  have hl := h u w hu x
  constructor
  · intro s
    apply hg _ (h1 s)
    · exact fun j => add_nonneg (flow_nonneg x u hb s j) hd.le
    · intro j
      dsimp
      linarith [hl s j]
  · intro j
    linarith [hl (lastTime ht) j,h2 j]

theorem near_box {x y : κ → ℝ} (hd : 0 < d) (hx : small d x) (h : x = y) :
    dist y 0 ≤ d := by
  rw [← h,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hd.le).mpr fun j => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 j)]
    exact hx.2 j

omit [Fintype κ] in
theorem margin {a : ℝ} (ha : 0 < a) (ha' : a < 1) (hg : Joint.Geometry G γ)
    (hu : x ∈ Upper.dilate a G) {y : κ → ℝ} (hy : 0 ≤ y)
    (h : ∀ j, y j ≤ x j + (1-a)*γ) : y ∈ G := by
  rw [Upper.dilate_image ha] at hu
  obtain ⟨z,hz,rfl⟩ := hu
  exact hg.down _ (hg.convex hz hg.box ha.le (sub_nonneg.mpr ha'.le) (by ring)) y hy h

end RenewableSelfRevision.NonlinearBlock
