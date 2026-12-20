import RenewableSelfRevision.Join.Mass

/-! The constant in the open block lower bound is independent of the
section horizon, starting offset and price. -/
noncomputable section
namespace RenewableSelfRevision.Join
open Markov Markov.Law Coefficient LogConcave Wiener MeasureTheory Set
open scoped NNReal InnerProductSpace Classical
variable {S A I F E V : Type*} [Fintype I] [Fintype F] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (M : S → A → E)
  (R : I ⊕ F → E →L[ℝ] ℝ) (H : E →L[ℝ] V)
  {T δ γ : ℝ} {G : Set (I ⊕ F → ℝ)}

omit [FiniteDimensional ℝ V] in
theorem priced_return (hclose : Closing R (Q.driver o M) H) (hG : Convex ℝ G)
    (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hu : ∀ y ∈ G, ∀ j, y j ≤ 1)
    (hk : IsCompact G) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, ∀ ht : 0 < T, ∀ x ∈ startDomain G, ∀ u z,
      c * sectionMass R (priceMap H z) (Q.driver o M) G T x * Real.exp (‖z‖/2) ≤
        Lower.tubeWeight Q o M (add_pos ht one_pos)
          (event R (add_nonneg ht.le zero_le_one) x G (offsets R (Q.driver o M)) δ) H u z := by
  obtain ⟨c,hc,h⟩ := uniform_closing R (Q.driver o M) H hδ hclose
  refine ⟨c,hc,fun T ht x hx u z => ?_⟩
  exact weighted_join R (Q.driver o M) H ht u z hc h hG hd hn hu hk.isClosed hδ hδ' hx
    (Lower.tube_integrable Q o M (add_pos ht one_pos) _ H (event_open ..) u z)

variable [DecidableEq I] [DecidableEq F]

theorem joint_return (hs : driverSplit R (Q.driver o M) H) (hG : Convex ℝ G)
    (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hu : ∀ y ∈ G, ∀ j, y j ≤ 1)
    (hk : IsCompact G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, ∀ ht : 0 < T, ∃ x ∈ startDomain G, ∀ u z,
      c * Real.exp (jointRate R (Q.driver o M) H G*T) * Real.exp (‖z‖/2) ≤
        Lower.tubeWeight Q o M (add_pos ht one_pos)
          (event R (add_nonneg ht.le zero_le_one) x G (offsets R (Q.driver o M)) δ)
            (projectedMark R (Q.driver o M) H) u z := by
  obtain ⟨c,hc,h⟩ := priced_return Q o M R _ (closing_of_split R (Q.driver o M) H hs)
    hG hd hn hu hk hδ hδ'
  refine ⟨c,hc,?_⟩
  intro T ht
  obtain ⟨x,hx,hz⟩ := joint_common_start R (Q.driver o M) H hs hG hd hn hk hγ hg ht
  refine ⟨x,hx,fun u z => ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz z) hc.le)
    (Real.exp_nonneg _)).trans (h T ht x hx u z)

end RenewableSelfRevision.Join
