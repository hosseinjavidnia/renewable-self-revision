import RenewableSelfRevision.Join.Event
import RenewableSelfRevision.Coefficient.Projected

/-! A uniformly stricter event lies inside the open graph. This avoids
assuming any positive probability for a boundary path. -/
noncomputable section
namespace RenewableSelfRevision.Join
open Markov.Law Coefficient Filter Topology
open scoped Classical InnerProductSpace
variable {ι I F E V : Type*} [Fintype I] [Fintype F] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : I ⊕ F → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
  {A : Submodule ℝ (I → ℝ)} {T δ : ℝ} (ht : 0 ≤ T)
  (x : I → ℝ) (G : Set (I ⊕ F → ℝ))

theorem closing_of_split [FiniteDimensional ℝ V] [DecidableEq I] [DecidableEq F]
    (H : E →L[ℝ] V) (hs : driverSplit R L H) :
    Closing R L (projectedMark R L H) := projected_chords R L H hs

def strong (u : Offset A F δ) (w : C(Time T,E)) : Prop :=
  (∀ t, WithinMargin G (6*δ) (state R x u w t)) ∧
  (∀ t i, 2*δ ≤ state R x u w t (.inl i)) ∧
  (∀ i, |(raw R ht u w).1 i| ≤ δ/2) ∧ (∀ j, (raw R ht u w).2 j ≤ δ/2)

omit [Fintype I] in
theorem free_stable {u v : Offset A F δ} {w q : C(Time T,E)}
    {r : ℝ} (hu : dist (slack v) (slack u) ≤ r)
    (hw : dist (Wiener.project (free R) T q) (Wiener.project (free R) T w) ≤ r)
    (t : Time T) (j : F) :
    |freePath R v q t j - freePath R u w t j| ≤ r + 2*r := by
  let a := Wiener.project (free R) T q
  let b := Wiener.project (free R) T w
  have he (s : Set.Iic t) : |a s.val j - b s.val j| ≤ r := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans ((ContinuousMap.dist_apply_le_dist _).trans hw)
  have h : |slack v j - slack u j| ≤ r := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans hu
  exact reflected_lipschitz _ _ (Wiener.prefix_bounded a t j) (Wiener.prefix_bounded b t j)
    h he ⟨t,Set.mem_Iic.mpr (le_refl t)⟩

theorem perturb (hd : 0 < δ) {u v : Offset A F δ} {w q : C(Time T,E)}
    (h : strong R ht x G u w)
    (hp : dist (pos v) (pos u) < δ/8) (hs : dist (slack v) (slack u) < δ/8)
    (hi : dist (Wiener.project (forced R) T q) (Wiener.project (forced R) T w) < δ/8)
    (hf : dist (Wiener.project (free R) T q) (Wiener.project (free R) T w) < δ/8) :
    safe R ht x G v q := by
  have hp' (i : I) := (dist_le_pi_dist _ _ i).trans hp.le
  have hi' (t : Time T) (i : I) : |R (.inl i) (q t) - R (.inl i) (w t)| ≤ δ/8 := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans ((ContinuousMap.dist_apply_le_dist t).trans hi.le)
  have ha (t : Time T) (i : I) :
      |state R x v q t (.inl i) - state R x u w t (.inl i)| ≤ δ/2 := by
    have e := hp' i
    rw [Real.dist_eq] at e
    simp only [state,start]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,
      (abs_le.mp (hi' t i)).1,(abs_le.mp (hi' t i)).2]
  have hb (t : Time T) (j : F) :=
    abs_le.mp (free_stable R hs.le hf.le t j)
  refine ⟨fun t => ?_,fun t i => ?_,fun i => ?_,fun j => ?_⟩
  · obtain ⟨z,hz,hz'⟩ := h.1 t
    refine ⟨z,hz,?_⟩
    rintro (i|j)
    · linarith [(abs_le.mp (ha t i)).2,hz' (.inl i)]
    · have h' : freePath R u w t j ≤ z (.inr j) + 6*δ := hz' (.inr j)
      change freePath R v q t j ≤ _
      linarith [(hb t j).2]
  · linarith [(abs_le.mp (ha t i)).1,h.2.1 t i]
  · have e := hp' i
    rw [Real.dist_eq] at e
    let t := Wiener.lastTime ht
    have eh : |pos u i + R (.inl i) (w t)| ≤ δ/2 := h.2.2.1 i
    change |pos v i + R (.inl i) (q t)| ≤ δ
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp eh).1,(abs_le.mp eh).2,(abs_le.mp e).1,
      (abs_le.mp e).2,(abs_le.mp (hi' t i)).1,(abs_le.mp (hi' t i)).2]
  · have h' : freePath R u w (Wiener.lastTime ht) j ≤ δ/2 := h.2.2.2 j
    change freePath R v q (Wiener.lastTime ht) j ≤ δ
    linarith [(hb (Wiener.lastTime ht) j).2]

theorem strong_event (hd : 0 < δ) {u : Offset A F δ} {w : C(Time T,E)}
    (h : strong R ht x G u w) : (u,w) ∈ event R ht x G A δ := by
  let p := (u,w)
  have h8 : 0 < δ/8 := by positivity
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Metric.tendsto_nhds.mp ((pos_continuous.comp continuous_fst).tendsto p) _ h8,
    Metric.tendsto_nhds.mp ((slack_continuous.comp continuous_fst).tendsto p) _ h8,
    Metric.tendsto_nhds.mp (((Wiener.project_continuous (forced R) T).comp
      continuous_snd).tendsto p) _ h8,
    Metric.tendsto_nhds.mp (((Wiener.project_continuous (free R) T).comp
      continuous_snd).tendsto p) _ h8] with q hp hs hi hf
  exact perturb R ht x G hd h hp hs hi hf

end RenewableSelfRevision.Join
