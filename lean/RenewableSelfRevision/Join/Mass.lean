import RenewableSelfRevision.Join.Tubes
import RenewableSelfRevision.Coefficient.Equality

/-! The prefix may determine the chord without a measurable selection.
Fubini is applied only to the actual measurable returning event. -/
noncomputable section
namespace RenewableSelfRevision.Join
open Markov.Law Coefficient LogConcave Wiener MeasureTheory Set
open scoped NNReal InnerProductSpace Classical
variable {ι I F E V : Type*} [Fintype I] [Fintype F] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : I ⊕ F → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E) (J : E →L[ℝ] V)
  {T δ : ℝ} (ht : 0 < T)
  {G : Set (I ⊕ F → ℝ)} {x : I → ℝ}
  (u : Offset (offsets R L) F δ) (z : V)

def payment (G : Set (I ⊕ F → ℝ)) (x : I → ℝ) :=
  returnWeight (event R (add_nonneg ht.le zero_le_one) x G (offsets R L) δ)
    (Lower.readMark (add_nonneg ht.le zero_le_one) J) u z

omit [Fintype I] [Fintype ι] in
theorem pay_gain (w v : C(ℝ≥0,E))
    (hw : w ∈ continuousEvent (uses R) G T x)
    (he : (u,centered (T+1) (splice T.toNNReal (w,v))) ∈
      event R (add_nonneg ht.le zero_le_one) x G (offsets R L) δ)
    (hg : ‖z‖/2 ≤ ⟪z,J (v 1 - v 0)⟫_ℝ) :
    Real.exp (‖z‖/2) * sectionWeight R (priceMap J z) G T x w ≤
      payment R L J ht u z G x (centered (T+1) (splice T.toNNReal (w,v))) := by
  rw [payment,returnWeight,Set.indicator_of_mem he,sectionWeight,Set.indicator_of_mem hw,
    ← Real.exp_add,Real.exp_le_exp]
  change ‖z‖/2 + ⟪z,J (w T.toNNReal - w 0)⟫_ℝ ≤
    ⟪z,J (splice T.toNNReal (w,v) (T+1).toNNReal - splice T.toNNReal (w,v) 0)⟫_ℝ
  rw [splice_last w v ht.le zero_le_one,Real.toNNReal_one,map_add,inner_add_right,add_comm]
  exact add_le_add_left hg _

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E]

def Uniform (δ c : ℝ) : Prop :=
  ∀ η ∈ offsets R L, ‖η‖ ≤ 2 → ∀ z : V,
    ∃ (l : E) (D : Set C(ℝ≥0,E)), forced R l = η ∧ (∀ j, R (.inr j) l < -3) ∧
      MeasurableSet D ∧ c ≤ (law L).real D ∧ ∀ v ∈ D,
        follows R δ l v ∧ ‖z‖/2 ≤ ⟪z,J (v 1 - v 0)⟫_ℝ

theorem weighted_join {c : ℝ} (hc : 0 < c) (hclose : Uniform R L J δ c)
    (hG : Convex ℝ G) (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y)
    (hu : ∀ y ∈ G, ∀ j, y j ≤ 1) (hk : IsClosed G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ startDomain G)
    (hi : Integrable (payment R L J ht u z G x) (window L (T+1))) :
    c * sectionMass R (priceMap J z) L G T x * Real.exp (‖z‖/2) ≤
      ∫ a, payment R L J ht u z G x a ∂window L (T+1) := by
  let f (w : C(ℝ≥0,E)) :=
    if w T.toNNReal - w 0 ∈ LinearMap.range L.toLinearMap then
      sectionWeight R (priceMap J z) G T x w else 0
  have he : sectionWeight R (priceMap J z) G T x =ᵐ[law L] f := by
    filter_upwards [support_ae L T] with w hw
    exact (if_pos hw).symm
  have hf := (sectionWeight_integrable R (priceMap J z) L hd hn hk T x).congr he
  let a := centered (T+1) ∘ splice (E:=E) T.toNNReal
  have ha : MeasurePreserving a ((law L).prod (law L)) (window L (T+1)) :=
    (centered_law L (T+1)).comp (splice_law L T.toNNReal)
  rw [← ha.map_eq] at hi ⊢
  let g := payment R L J ht u z G x ∘ a
  have hgi : Integrable g ((law L).prod (law L)) := hi.comp_measurable ha.measurable
  have hnn : ∀ p, 0 ≤ g p := fun p => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  rw [show sectionMass R (priceMap J z) L G T x = ∫ w, f w ∂law L from integral_congr_ae he,
    mul_right_comm,integral_map ha.measurable.aemeasurable hi.aestronglyMeasurable]
  refine prefix_suffix_lower hf hgi hnn hc.le (Real.exp_nonneg _) ?_
  intro w hw
  have hs : w T.toNNReal - w 0 ∈ LinearMap.range L.toLinearMap := by
    by_contra h
    unfold f at hw
    rw [if_neg h] at hw
    exact (lt_irrefl _ hw)
  have hacc : w ∈ continuousEvent (uses R) G T x := by
    by_contra h
    unfold f at hw
    rw [if_pos hs,sectionWeight,Set.indicator_of_notMem h] at hw
    exact (lt_irrefl _ hw)
  obtain ⟨l,D,hl,hf',hD,hc',hv⟩ :=
    hclose _ (target_mem R L w u hs) (target_le R x u w hn hu ht.le hδ' hx hacc) z
  refine ⟨D,hD,hc',?_⟩
  intro v hv'
  have e := joined_event R x u w v ht.le hδ hδ' hn hu hG hx hacc hl hf' (hv v hv').1
  unfold f
  rw [if_pos hs]
  exact pay_gain R L J ht u z w v hacc e (hv v hv').2

end RenewableSelfRevision.Join
