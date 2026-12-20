import RenewableSelfRevision.Remote.Correlation
import RenewableSelfRevision.Remote.Extremes

noncomputable section
namespace RenewableSelfRevision.Remote
open scoped Classical

theorem split_avg (p : ℝ) (m n : ℕ) (f : Word → ℝ) :
    avg p (m+n) f = avg p m (fun u => avg p n (fun v => f (u++v))) := by
  induction m generalizing f with
  | zero => simp [avg]
  | succ m ih => rw [Nat.succ_add,avg,avg,ih,ih]; rfl

theorem orientation_split (s : Bool) (u v : Word) :
    orientation s (u++v) = orientation (orientation s u) v := by
  induction u generalizing s with
  | nil => simp [orientation]
  | cons a u ih => simp [orientation,ih]

theorem lag (p : ℝ) (s : Bool) (m j : ℕ) :
    avg p (m+j) (fun w => sign (orientation s (w.take m)) * sign (orientation s w)) =
      corr p ^ j := by
  rw [split_avg,←avg_const p m (corr p ^ j)]
  apply avg_congr
  intro u hu
  simp only [←hu,List.take_left,orientation_split,autocorrelation]

theorem fair_full (n : ℕ) (f : Word → ℝ) :
    (avg (1/2) n (fun w => f (path false w)) + avg (1/2) n (fun w => f (path true w)))/2 =
      avg (1/2) n f := by
  induction n generalizing f with
  | zero => simp [avg,path]
  | succ n ih =>
    rw [avg,avg,avg,←ih (fun w => f (false::w)),←ih (fun w => f (true::w))]
    simp only [path,lead,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true]
    ring

theorem fair_future (s : Bool) (n : ℕ) (f : Word → ℝ) :
    avg (1/2) (n+1) (fun w => f (path s w)) = avg (1/2) n (fun w => f (s::w)) := by
  rw [avg,←fair_full n (fun w => f (s::w))]
  cases s <;> simp only [path,lead,Bool.false_eq_true,if_false,if_true,
    Bool.not_false,Bool.not_true] <;> ring

theorem inherited (B n : ℕ) (s : Bool) (x y : ℤ)
    (h : paid B x y (path s (List.replicate n false))) :
    if s then x+n ≤ B else y+n ≤ B := by
  rw [always] at h
  induction n generalizing x y with
  | zero =>
    simp only [List.replicate_zero,paid] at h
    cases s <;> simp [gate] at h ⊢ <;> omega
  | succ n ih =>
    rw [List.replicate_succ,paid] at h
    specialize ih _ _ h.2
    cases s <;> simp [update,use] at ih ⊢ <;> omega

theorem loaded (B n : ℕ) (s : Bool) (x y : ℤ) (hu : x ≤ B)
    (hB : 0 < B) (hv : y ≤ B) (h : if s then x < B else y < B) :
    paid B x y (path s (List.replicate n true)) := by
  induction n generalizing s x y with
  | zero => exact ⟨hu,hv⟩
  | succ n ih =>
    rw [List.replicate_succ,path,paid]
    refine ⟨⟨hu,hv⟩,ih _ _ _ ?_ ?_ ?_⟩ <;>
      cases s <;> simp [lead,update,use] at h ⊢ <;> omega

/-- Both batteries keep their stored content. All future incident power is lost. -/
def cut (B : ℕ) (x y : ℤ) : Word → Prop
  | [] => gate B x y
  | s::w => gate B x y ∧ cut B (if s then x+1 else x) (if s then y else y+1) w

theorem erase {B : ℕ} {x y : ℤ} {w : Word} (h : cut B x y w) :
    (w.length : ℤ) ≤ 2*(B:ℤ)-x-y := by
  induction w generalizing x y with
  | nil => simp [cut,gate] at h ⊢; omega
  | cons a w ih =>
    rw [cut] at h
    specialize ih h.2
    cases a <;> simp at ih ⊢ <;> omega

end RenewableSelfRevision.Remote
