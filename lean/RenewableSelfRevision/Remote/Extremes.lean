import RenewableSelfRevision.Remote.Swap

noncomputable section
namespace RenewableSelfRevision.Remote
open Finset Filter Real
open scoped Classical Topology

theorem avg_extreme (n : ℕ) (f : Word → ℝ) (a : Bool) :
    avg (if a then 1 else 0) n f = f (List.replicate n a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avg,ih,ih,List.replicate_succ]
    cases a <;> simp

theorem always (s : Bool) (n : ℕ) :
    path s (List.replicate n false) = List.replicate n s := by
  induction n with
  | zero => simp [path]
  | succ n ih => simp [List.replicate_succ,path,lead,ih]

theorem no_swap (B n : ℕ) (s : Bool) :
    probability 0 B s n = if n ≤ B then 1 else 0 := by
  have hh (n : ℕ) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      paid B x y (List.replicate n s) ↔
      (if s then x+n ≤ B ∧ y ≤ B else x ≤ B ∧ y+n ≤ B) := by
    induction n generalizing x y with
    | zero => simp [paid,gate]
    | succ n ih =>
      rw [List.replicate_succ,paid,ih (update x s) (update y (!s)) (le_max_left _ _) (le_max_left _ _)]
      cases s <;> simp [gate,update,use] <;> omega
  unfold probability test
  have he := avg_extreme n (fun w => if good B (path s w) then (1:ℝ) else 0) false
  simp only [Bool.false_eq_true,if_false] at he
  rw [he,always,good,hh _ 0 0 le_rfl le_rfl]
  cases s <;> simp

theorem alternating (B n : ℕ) (s : Bool) (hB : 0 < B) :
    probability 1 B s n = 1 := by
  have hh (n : ℕ) (s : Bool) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ B)
      (hv : y ≤ B) (h : if s then x < B else y < B) :
      paid B x y (path s (List.replicate n true)) := by
    induction n generalizing x y s with
    | zero => exact ⟨hu,hv⟩
    | succ n ih =>
      rw [List.replicate_succ,path,paid]
      refine ⟨⟨hu,hv⟩,ih _ _ _ (le_max_left _ _) (le_max_left _ _) ?_ ?_ ?_⟩ <;>
        cases s <;> simp [lead,update,use] at h ⊢ <;> omega
  unfold probability test
  have he := avg_extreme n (fun w => if good B (path s w) then (1:ℝ) else 0) true
  simp only [if_true] at he
  rw [he]
  exact if_pos (hh _ _ _ _ le_rfl le_rfl (by omega) (by omega) (by split <;> omega))

end RenewableSelfRevision.Remote
