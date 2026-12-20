import RenewableSelfRevision.Perron.Uniform
import RenewableSelfRevision.Markov.Cycles

/-! No positive circuit implies a common finite payment guard. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law Block Reserve
open scoped Topology Classical
variable {S A I : Type*} [Fintype A] (Q : Law S A) (Y : S → A → ℝ)

def positiveCircuit : Prop :=
  ∃ i w, Q.admissible i w ∧ Q.last i w = i ∧ 0 < Q.accumulated Y i w

theorem reach_word (i j : S) : ∃ w, Q.admissible i w ∧ Q.last i w = j := by
  induction Q.reach i j using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],trivial,rfl⟩
  | @head k l hop _ ih =>
    obtain ⟨a,ha,rfl⟩ := hop
    obtain ⟨w,hw,he⟩ := ih
    exact ⟨a::w,⟨ha,hw⟩,he⟩

variable [Fintype S]

theorem closed_bound (h : ¬ positiveCircuit Q Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ i w, Q.admissible i w → Q.accumulated Y i w ≤ C := by
  choose v hv he using reach_word Q
  obtain ⟨C,hC,hh⟩ := finite_bound (fun p : S × S => Q.accumulated Y p.1 (v p.1 p.2))
  refine ⟨C,hC,?_⟩
  intro i w hw
  let j := Q.last i w
  have hc : Q.accumulated Y i (w++v j i) ≤ 0 := by
    refine le_of_not_gt fun h' => h ⟨i,w++v j i,?_,?_,h'⟩
    · rw [admissible_append]
      exact ⟨hw,hv j i⟩
    · rw [last_append]
      exact he j i
  rw [accumulated_append] at hc
  have hk : -C ≤ Q.accumulated Y j (v j i) := (abs_le.mp (hh (j,i))).1
  unfold j at *
  linarith

omit [Fintype S] in
theorem interval_of_word_bound {C : ℝ}
    (hc : ∀ i w, Q.admissible i w → Q.accumulated Y i w ≤ C)
    (i : S) (w : List A) (hw : Q.admissible i w) {l k : ℕ} (hl : l ≤ k) :
    Q.partialSum Y i w k - Q.partialSum Y i w l ≤ C := by
  rw [← Nat.add_sub_of_le hl,partialSum,partialSum,List.take_add,accumulated_append,
    add_sub_cancel_left]
  have hw' : Q.admissible (Q.last i (w.take l)) (w.drop l) :=
    ((Q.admissible_append i (w.take l) (w.drop l)).mp (by rwa [List.take_append_drop])).2
  exact hc _ _ ((Q.admissible_append _ _ ((w.drop l).drop (k-l))).mp
    (by rwa [List.take_append_drop])).1

theorem bounded_reserve (L : S → A → List ℝ) (h : ¬ positiveCircuit Q (net L)) :
    ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → funded B B (Q.book L i w) := by
  obtain ⟨C,_,hc⟩ := closed_bound Q _ h
  obtain ⟨K,hK,hL⟩ := finite_lists (fun _ : Unit => L)
  filter_upwards [eventually_ge_atTop (C+2*K)] with B hB
  intro i w hw
  have hh (a b c : List ℝ) (he : Q.book L i w = a ++ b ++ c) : b.sum ≤ B := by
    have hu := Q.segment_correction L hK.le (hL ()) i w a.length (a++b).length
    have hk := interval_of_word_bound Q _ hc i w hw
      (Q.completed_mono L i w (show a.length ≤ (a++b).length by simp))
    rw [he,List.take_left,List.append_assoc,List.take_left,List.sum_append,add_sub_cancel_left] at hu
    linarith
  have hi := funded_iff (B := B) (le_refl (0:ℝ)) (Q.book L i w)
  rw [sub_zero] at hi
  rw [hi]
  intro a b hab
  rw [run_le (le_refl 0),zero_add]
  exact ⟨hh [] a b hab,fun c d hcd => hh c d b (by rwa [hcd] at hab)⟩

variable [Fintype I] (L : I → S → A → List ℝ)

theorem bounded_channels (h : ∀ j, ¬positiveCircuit Q (net (L j))) :
    ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → paid Q L B i 0 w := by
  filter_upwards [eventually_all.mpr fun j => bounded_reserve Q (L j) (h j)] with B hB
  intro i w hw j
  simpa only [Pi.zero_apply,sub_zero] using hB j i w hw

end RenewableSelfRevision.Perron
