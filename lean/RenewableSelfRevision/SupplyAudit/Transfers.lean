import RenewableSelfRevision.Allocation.Returns
import RenewableSelfRevision.Supply.BinLaw

/-! Payment of a word in the exact order of its physical transfers. Here
positive letters are withdrawals and the menu stores the opposite sign. -/
namespace RenewableSelfRevision.Supply
open Reserve
open scoped Classical

theorem pieces {K : ℝ} {w : List ℝ} (hk : (w.map (fun x => |x|)).sum ≤ K)
    (u v z : List ℝ) (hw : w = u ++ v ++ z) : |v.sum| ≤ K := by
  have hn (l : List ℝ) : 0 ≤ (l.map (fun x => |x|)).sum :=
    List.sum_nonneg fun x h => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp h; exact abs_nonneg _
  have hb (l : List ℝ) : |l.sum| ≤ (l.map (fun x => |x|)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons,List.map_cons,List.sum_cons]
      exact (abs_add_le a l.sum).trans (add_le_add le_rfl ih)
  rw [hw,List.map_append,List.map_append,List.sum_append,List.sum_append] at hk
  linarith only [hn u,hn z,hb v,hk]

theorem exact_replay {K s B g : ℝ} {w : List ℝ}
    (hk : (w.map (fun x => |x|)).sum ≤ K) (hg : g = -w.sum) (ha : K ≤ s) (hs : s ≤ B) :
    -K ≤ g ∧ funded B s w ∧ min (s+g) (B-K) ≤ B - run (B-s) w ∧
      B - run (B-s) w ≤ s+g := by
  have hp (a b c : List ℝ) (h : w = a ++ b ++ c) := (le_abs_self b.sum).trans
    (pieces hk a b c h)
  have he := sub_nonneg.mpr hs
  have hu := ((run_le he w (run (B-s) w)).mp le_rfl).1
  refine ⟨?_,(finite_return_schedule hs w).mpr ⟨?_,?_⟩,?_,?_⟩
  · have hh := hp [] w [] (by simp)
    linarith
  · intro a b h
    exact (hp [] a b (by simpa)).trans ha
  · intro a b c h
    exact (hp a b c h).trans (ha.trans hs)
  · apply le_sub_comm.mpr
    apply (run_le he w _).mpr
    constructor
    · linarith only [hg,min_le_left (s+g) (B-K)]
    · intro a b h
      linarith only [hp a b [] (by simpa),min_le_right (s+g) (B-K)]
  linarith

namespace Menu.UnitLaw
variable {S E A J X : Type} [Fintype X] {M : Menu S E A J}
  {L : M.UnitLaw X} {K B : ℝ}

theorem paid_replay (w : E → J → List ℝ) (hn : 0 ≤ K)
    (hk : ∀ e j, ((w e j).map (fun x => |x|)).sum ≤ K)
    (hg : ∀ e j, M.material e j = -(w e j).sum)
    (hs : ∀ i j, L.stock i j ≤ B)
    (ha : ∀ i e, M.src e = L.mode i →
      (∀ j, funded B (L.stock i j) (w e j)) → ∑ k, L.weight i e k = M.p e)
    (hl : ∀ i e k, 0 < L.weight i e k → ∀ j,
      L.stock k j = B - Reserve.run (B-L.stock i j) (w e j)) : L.Replay K B := by
  refine ⟨hn,fun e j => (exact_replay (hk e j) (hg e j)
      (s:=K) (B:=K) le_rfl le_rfl).1,?_,?_⟩
  · intro i hi e he
    exact ha i e he fun j => (exact_replay (hk e j) (hg e j) (hi j) (hs i j)).2.1
  · intro i hi e k he j
    rw [hl i e k he]
    exact (exact_replay (hk e j) (hg e j) (hi j) (hs i j)).2.2.1
end Menu.UnitLaw
end RenewableSelfRevision.Supply
