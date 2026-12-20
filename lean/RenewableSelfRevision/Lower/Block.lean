import RenewableSelfRevision.Markov.Companions
import RenewableSelfRevision.Coefficient.Transfer

/-! Block alphabet, physical path prices and the actual Markov weight
of an accepted block. The finite alphabet is exactly the set of action
lists of the given length, including zero-weight words. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Finset Filter Topology MeasureTheory
open scoped Classical InnerProductSpace
variable {S A κ X E V : Type*} [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (M : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 ≤ T) (G : Set (X × C(Time T,E)))
  (J : E →L[ℝ] V) (C : ℝ)

abbrev Letters (A : Type*) [Fintype A] (T C : ℝ) := ↥(histories A (horizon T C))

def block (s : S × X) (w : List A) := Q.scaledPath M s.1 T C w

def passes (s : S × X) (w : List A) : Prop :=
  Q.checks L C s.1 w ∧ (s.2, block Q M (T := T) C s w) ∈ G

def massAt (s : S × X) (w : Letters A T C) :=
  if passes Q M L G C s w.val then Q.weightPath s.1 w.val else 0

def readMark (w : C(Time T,E)) := J (w (Wiener.lastTime ht))

def markAt (s : S × X) (w : Letters A T C) :=
  readMark ht J (block Q M C s w.val)

def next (update : X → C(Time T,E) → X) (s : S × X) (w : Letters A T C) :=
  (Q.last s.1 w.val,update s.2 (block Q M C s w.val))

theorem mass_nn (s : S × X) (w : Letters A T C) : 0 ≤ massAt Q M L G C s w := by
  unfold massAt
  split_ifs
  · exact Q.weightPath_nn _ _
  · exact le_rfl

theorem row_formula (s : S × X) (z : V) :
    blockMass (massAt Q M L G C s) (markAt Q M ht J C s) z =
    Q.expect (horizon T C) s.1 (fun w => if Q.checks L C s.1 w then
      returnWeight G (readMark ht J) s.2 z (block Q M C s w) else 0) := by
  rw [blockMass,Law.expect]
  conv_rhs => rw [← Finset.sum_attach]
  apply sum_congr rfl
  intro w _
  by_cases ha : Q.checks L C s.1 w.val <;>
    by_cases hb : (s.2, block Q M (T := T) C s w.val) ∈ G <;>
    simp [ha,hb,massAt,markAt,passes,returnWeight]

theorem row_le_one (s : S × X) :
    blockMass (massAt Q M L G C s) (markAt Q M ht J C s) 0 ≤ 1 := by
  rw [row_formula,← Q.expect_const (horizon T C) s.1 (1:ℝ)]
  apply Q.expect_mono
  intro w _
  split_ifs
  · simp [returnWeight,Set.indicator]; split <;> norm_num
  · exact zero_le_one

theorem mark_formula (s : S × X) (w : Letters A T C) :
    markAt Q M ht J C s w = C⁻¹ • J (Q.accumulated M s.1 w.val) := by
  rw [markAt,readMark,block,Wiener.lastTime,
    Q.full_endpoint M s.1 ht C ((mem_histories ..).mp w.property),map_smul]

theorem mark_bound [Fintype S] :
    ∃ K : ℝ, ∀ (s : S × X) w, ‖markAt Q M ht J C s w‖ ≤ K := by
  obtain ⟨K,_,hk⟩ := finite_bound (fun p : S × Letters A T C =>
    ‖C⁻¹ • J (Q.accumulated M p.1 p.2.val)‖)
  refine ⟨K,fun s w => ?_⟩
  rw [mark_formula]
  exact (le_abs_self _).trans (hk (s.1,w))

end RenewableSelfRevision.Lower
