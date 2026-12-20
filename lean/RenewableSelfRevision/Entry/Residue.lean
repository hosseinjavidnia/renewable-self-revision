import RenewableSelfRevision.Entry.Marks

/-! No terminal restriction. Stop in the last charged component and
continue for as many steps as needed to realize any residue. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {S E X : Type*}

namespace Graph
variable {G : Graph S E} {i j : S} {w : List E}

theorem split_at (h : G.valid i w) (k : ℕ) :
    G.valid i (w.take k) ∧ G.valid (G.last i (w.take k)) (w.drop k) :=
  (G.valid_append ..).mp (by rwa [List.take_append_drop])

theorem loop_extend (h : G.walk i i w) (hw : 0 < w.length) (n : ℕ) :
    ∃ v, G.valid i v ∧ v.length = n := by
  have hh (k : ℕ) : ∃ v, G.walk i i v ∧ k ≤ v.length := by
    induction k with
    | zero => exact ⟨[],walk.nil G i,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨v,hv,hk⟩ := ih
      exact ⟨_,hv.join h,by rw [List.length_append]; omega⟩
  obtain ⟨v,hv,hn⟩ := hh n
  exact ⟨_,(split_at hv.1 n).1,by rw [List.length_take,min_eq_left hn]⟩

theorem acyclic_length [Fintype S] (h : G.valid i w)
    (hn : ∀ j, G.reaches i j → ∀ v, G.walk j j v → v.length = 0) :
    w.length < Fintype.card S := by
  let f : Fin (w.length+1) → S := fun k => G.last i (w.take k)
  have he (a b : Fin (w.length+1)) (hab : a < b) (hh : f a = f b) : False := by
    have hu := (split_at h b).1
    have hk : (a:ℕ) ≤ b := hab.le
    have hv := (split_at hu a).2
    rw [List.take_take,min_eq_left hk] at hv
    have hh' : G.walk (f a) (f a) ((w.take b).drop a) := by
      refine ⟨hv,?_⟩
      change G.last (G.last i (w.take a)) _ = _
      have hg : w.take a = (w.take b).take a := by rw [List.take_take,min_eq_left hk]
      rw [←last_append,hg,List.take_append_drop]
      exact hh.symm
    have hz := hn (f a) ⟨w.take a,(split_at h a).1,rfl⟩ _ hh'
    rw [List.length_drop,List.length_take] at hz
    omega
  have hi : Function.Injective f := fun a b hh =>
    le_antisymm (le_of_not_gt fun h => he b a h hh.symm) (le_of_not_gt fun h => he a b h hh)
  simpa using Fintype.card_le_of_injective _ hi

end Graph

namespace Ticket
variable [Fintype E] [Fintype S] [NormedAddCommGroup X] (T : Ticket S E X)

theorem any_residue {M : ℕ} (hm : 0 < M) (a : ℕ) {x : E → ℝ}
    (ht : ∀ i, 0 < T.terminal i) (h : T.graph.Flow x)
    {w : List E} (hw : T.graph.valid T.start w)
    (hv : ∀ e, 0 < x e → T.graph.visits T.start w (T.graph.src e)) :
    T.witness M a x := by
  let I := {e : E // 0 < x e}
  have hn : Nonempty I := by
    obtain ⟨e,_,he⟩ := (sum_pos_iff_of_nonneg fun e _ => h.simplex.1 e).mp
      (h.simplex.2.symm ▸ zero_lt_one)
    exact ⟨⟨e,he⟩⟩
  choose k hk hs using fun e : I => hv e.val e.property
  obtain ⟨e,_,hmax⟩ := exists_max_image univ k univ_nonempty
  obtain ⟨h1,h2⟩ := hs e
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv'⟩ := (T.graph.return_edge x h e.val e.property).trans h2
  have he : T.graph.walk (T.graph.src e.val) (T.graph.dst e.val) [e.val] :=
    ⟨⟨rfl,trivial⟩,rfl⟩
  let m := k e
  obtain ⟨b,hb,hb'⟩ := loop_extend ((hu.join he).join hv') (by simp) (M*m+a-m)
  have hh : (w.take m).length = m := by rw [List.length_take,min_eq_left (hk e)]
  refine ⟨w.take m ++ b,(T.graph.valid_append ..).mpr ⟨(split_at hw m).1,hb⟩,ht _,?_,?_⟩
  · rw [List.length_append,hh,hb',Nat.add_sub_of_le
      ((Nat.le_mul_of_pos_left m hm).trans (Nat.le_add_right ..))]
    exact Nat.ModEq.self_mul_add
  · intro j hj
    let d : I := ⟨j,hj⟩
    have hd : k d ≤ m := hmax d (mem_univ d)
    refine ⟨k d,by rw [List.length_append,hh]; omega,?_⟩
    rw [List.take_append_of_le_length (hd.trans_eq hh.symm),List.take_take,min_eq_left hd]
    exact hs d

end Ticket
end RenewableSelfRevision.Entry
