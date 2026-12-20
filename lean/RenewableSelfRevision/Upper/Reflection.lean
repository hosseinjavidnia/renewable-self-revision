import RenewableSelfRevision.Upper.Order

/-! A one-sided deterministic margin implies a vanishing enlargement of
the closed Brownian event. The limit at zero margin is exact. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov Markov.Law Filter Topology MeasureTheory Coefficient
open scoped Classical
variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {G : Set (κ → ℝ)} (X : E →L[ℝ] (κ → ℝ))

def relaxed (T : ℝ) (G : Set (κ → ℝ)) (X : E →L[ℝ] (κ → ℝ)) :=
  {p : ℝ × C(Time T,E) | ∀ t,
    Metric.infDist (Wiener.reflectionAt 0 (Wiener.project X T p.2) t) G ≤ p.1}

theorem relaxed_closed (T : ℝ) (G : Set (κ → ℝ)) : IsClosed (relaxed T G X) := by
  rw [relaxed,Set.setOf_forall]
  exact isClosed_iInter fun t => isClosed_le
    ((Metric.continuous_infDist_pt G).comp ((Wiener.reflection_continuous 0 t).comp
      ((Wiener.project_continuous X T).comp continuous_snd))) continuous_fst

omit [Fintype κ] in
theorem reflection_nn (w : C(Time T, κ → ℝ)) (t : Time T) :
    0 ≤ Wiener.reflectionAt 0 w t := by
  intro j
  exact reflected_nonneg (Wiener.prefix_bounded w t j) ⟨⟨t,Set.mem_Iic.mpr (le_refl t)⟩,rfl⟩ _

theorem infDist_of_margin (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y)
    {d : ℝ} (hd' : 0 ≤ d) {x : κ → ℝ} (hx : 0 ≤ x) (h : WithinMargin G d x) :
    Metric.infDist x G ≤ d := by
  obtain ⟨y,hy,le⟩ := h
  let z (j : κ) := min (x j) (y j)
  have hz : z ∈ G := hd y hy z (fun j => le_min (hx j) (hn y hy j))
    (fun _ => min_le_right _ _)
  apply le_trans (Metric.infDist_le_dist_of_mem hz)
  apply (dist_pi_le_iff hd').mpr
  intro j
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (min_le_left (x j) (y j)))]
  apply sub_le_iff_le_add'.mpr
  rcases le_total (x j) (y j) with hh|hh
  · rw [min_eq_left hh]
    exact le_add_of_nonneg_right hd'
  · rw [min_eq_right hh]
    exact le j

theorem relaxed_of_margin (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y)
    {d : ℝ} (hd' : 0 ≤ d) (w : C(Time T,E))
    (h : ∀ t, WithinMargin G d (Wiener.reflectionAt 0 (Wiener.project X T w) t)) :
    (d,w) ∈ relaxed T G X :=
  fun t => infDist_of_margin hd hn hd' (reflection_nn _ _) (h t)

theorem relaxed_zero (hc : IsClosed G) (hne : G.Nonempty) (w : C(Time T,E)) :
    (0,w) ∈ relaxed T G X ↔ Wiener.project X T w ∈ Wiener.reflectedEvent T G 0 := by
  constructor
  · intro h t
    rw [← hc.closure_eq,Metric.mem_closure_iff_infDist_zero hne]
    exact le_antisymm (h t) Metric.infDist_nonneg
  · intro h t
    exact (Metric.infDist_zero_of_mem (h t)).le

end RenewableSelfRevision.Upper

namespace RenewableSelfRevision.Upper
open Markov Markov.Law Filter Topology MeasureTheory
open scoped Classical
variable {ι κ S A E : Type*} [Fintype ι] [Fintype κ] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (L : (ι → ℝ) →L[ℝ] E)
  (Q : Law S A) (o : S) (Y : S → A → E)
  {T : ℝ} (ht : 0 ≤ T) (X : E →L[ℝ] (κ → ℝ))
  (g : E →L[ℝ] ℝ) (G : Set (κ → ℝ))

def brownianMass :=
  ∫ w in Wiener.project X T ⁻¹' Wiener.reflectedEvent T G 0,
    Wiener.terminalWeight ht g w ∂Wiener.window L T

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem zero_margin_integral (hc : IsClosed G) (hne : G.Nonempty) :
    (∫ w, weight ht g (relaxed T G X) (0,w) ∂Wiener.window L T) =
      brownianMass L ht X g G := by
  have ha := (Wiener.project_continuous X T).measurable
    (Wiener.reflected_closed T hc 0).measurableSet
  rw [brownianMass,← integral_indicator ha]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : (0,w) ∈ relaxed T G X
  · simp [weight,hw,(relaxed_zero X hc hne w).mp hw]
  · simp [weight,hw,mt (relaxed_zero X hc hne w).mpr hw]

theorem reflected_upper {p : S → List A → ℝ} {F : ℝ → ℝ → S → List A → Prop}
    {base C K D r : ℝ} (hp : Factor Q p F base C K) (hm : Current Q Y g F D)
    (hy : Q.center o (Q.row Y) = 0) (hT : 0 < T) (hc : IsClosed G) (hne : G.Nonempty)
    {δ : ℝ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (hi : GoodBlocks Q o Y (relaxed T G X) δ F)
    (hu : brownianMass (Q.driver o (Q.correct o Y)) hT.le X g G < Real.exp (T*r)) :
    Ordered p F base r := by
  apply closed_upper Q o Y g _ δ hp hm hy hT (relaxed_closed X T G) hd hi
  rwa [zero_margin_integral _ _ _ _ _ hc hne]

end RenewableSelfRevision.Upper
