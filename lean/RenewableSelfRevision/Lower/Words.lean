import RenewableSelfRevision.Lower.Transfer
import RenewableSelfRevision.Markov.Cycles

/-! Interpretation of the finite centered-control formula on original,
unconditioned words. No reflection or change of stock at an artificial cut. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Finset
open scoped Classical
variable {S A κ X E V : Type*} [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (M : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 < T) (G : Set (X × C(Time T,E)))
  (J : E →L[ℝ] V) (update : X → C(Time T,E) → X) (C : ℝ)

inductive Route : ℕ → S × X → List A → Prop where
  | done (s) : Route 0 s []
  | join {k : ℕ} {s : S × X} (v : Letters A T C) {w : List A}
      (hv : Q.admissible s.1 v.val) (ha : passes Q M L G C s v.val)
      (hs : Route k (next Q M C update s v) w) :
      Route (k+1) s (v.val ++ w)

theorem Route.admissible {k : ℕ} {s : S × X} {w : List A}
    (h : Route Q M L G update C k s w) : Q.admissible s.1 w := by
  induction h with
  | done => exact trivial
  | join _ hv _ _ ih => exact (Q.admissible_append ..).mpr ⟨hv,ih⟩

theorem Route.length {k : ℕ} {s : S × X} {w : List A}
    (h : Route Q M L G update C k s w) : w.length = k*horizon T C := by
  induction h with
  | done => simp
  | join v _ _ _ ih =>
    rw [List.length_append,ih,(mem_histories ..).mp v.property,Nat.succ_mul,add_comm]

theorem dominates (r : ℝ) (k : ℕ) (s : S × X) (x : V)
    (P : List A → Prop)
    (hp : ∀ w, Route Q M L G update C k s w →
      ‖x+C⁻¹ • J (Q.accumulated M s.1 w)‖ ≤ r → P w) :
    windowMass (next Q M C update) (massAt Q M L G C) (markAt Q M ht.le J C) r k s x ≤
      Q.probability (k*horizon T C) s.1 P := by
  induction k generalizing s x P with
  | zero =>
    rw [windowMass,probability,zero_mul,expect_zero]
    split_ifs with h h'
    · exact le_rfl
    · exact False.elim (h' (hp [] (.done s) (by simpa [accumulated] using h)))
    · norm_num
    · exact le_rfl
  | succ k ih =>
    rw [windowMass,probability,Nat.succ_mul,add_comm,expect_split,Law.expect]
    conv_rhs => rw [← Finset.sum_attach]
    apply sum_le_sum
    intro v _
    rw [smul_eq_mul,massAt]
    by_cases h : Q.admissible s.1 v.val
    · split_ifs with ha
      · apply mul_le_mul_of_nonneg_left _ (Q.weightPath_nn _ _)
        apply ih (next Q M C update s v) _ (fun w => P (v.val++w))
        intro w hw hr
        apply hp _ (.join v h ha hw)
        rw [accumulated_append,map_add,smul_add,← add_assoc,← mark_formula Q M ht.le J C s v]
        exact hr
      · rw [zero_mul]
        apply mul_nonneg (Q.weightPath_nn _ _)
        unfold Law.expect
        exact sum_nonneg fun w _ => mul_nonneg (Q.weightPath_nn _ _) (by dsimp only; split <;> norm_num)
    · have he := le_antisymm (le_of_not_gt (mt (Q.weightPath_pos ..).mp h)) (Q.weightPath_nn _ _)
      simp [he]

end RenewableSelfRevision.Lower
