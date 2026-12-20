import RenewableSelfRevision.Lower.Block

noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Finset Filter Topology MeasureTheory
open scoped Classical InnerProductSpace
variable {S A κ X E V : Type*} [Fintype S] [Fintype A] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (M : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 ≤ T) (G : Set (X × C(Time T,E)))
  (J : E →L[ℝ] V) {C R : ℝ}

def price (z : V) := (innerSL ℝ z).comp J

theorem return_square (x : X) (z : V) (w : C(Time T,E)) :
    returnWeight G (readMark ht J) x z w ^ 2 ≤
      Wiener.terminalWeight ht ((2:ℝ) • price J z) w := by
  rw [← Wiener.terminal_sq]
  by_cases hw : (x,w) ∈ G
  · rw [returnWeight,Set.indicator_of_mem hw]
    exact le_rfl
  · rw [returnWeight,Set.indicator_of_notMem hw]
    simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (Wiener.terminalWeight ht (price J z) w)

theorem second_moments (hm : ∀ i, Q.row M i = 0) (hR : 0 < R) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ C in atTop, ∀ (s : S × X) (z : V), ‖z‖ ≤ R →
      Q.expect (horizon T C) s.1 (fun w =>
        returnWeight G (readMark ht J) s.2 z (block Q M C s w) ^ 2) ≤ U := by
  obtain ⟨K,hK,h⟩ := finite_bound (fun p : S × A => ‖J (M p.1 p.2)‖)
  let d := 2*(R*K)
  refine ⟨Real.exp (T*d^2),Real.exp_pos _,?_⟩
  filter_upwards [eventually_ge_atTop d,eventually_gt_atTop (0:ℝ)] with C hC hp
  intro s z hz
  have hh (i : S) (a : A) : |((2:ℝ) • price J z) (M i a)| ≤ d := by
    change |(2:ℝ)*⟪z,J (M i a)⟫_ℝ| ≤ _
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hz ((le_abs_self _).trans (h (i,a))) (norm_nonneg _) hR.le)) (by norm_num)
  have he := Q.endpoint_bound hm _ ht hp hC hh s.1
  rw [sequenceLaw,distribution_integral] at he
  exact le_trans (Q.expect_mono (fun w _ => return_square ht G J s.2 z _)) he

theorem row_approx (o : S) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (ht' : 0 < T) (hm : ∀ i, Q.row M i = 0) (hR : 0 < R) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ C in atTop, ∀ (s : S × X) (z : V), ‖z‖ ≤ R →
      (∫ w, returnWeight G (readMark ht J) s.2 z w
        ∂(Q.sequenceLaw (T := T) M s.1 C : Measure C(Time T,E))) - ε ≤
         blockMass (massAt Q M L G C s) (markAt Q M ht J C s) z := by
  obtain ⟨U,hU,h⟩ := second_moments Q M ht G J hm hR
  filter_upwards [h,Q.covered_loss o L ht' hL hU he] with C hmC hC
  intro s z hz
  rw [row_formula,sequenceLaw,distribution_integral]
  exact hC s.1 _ (fun w => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _) (hmC s z hz)

end RenewableSelfRevision.Lower
