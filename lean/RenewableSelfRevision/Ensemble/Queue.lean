import RenewableSelfRevision.Ensemble.Band

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Ensemble.Profiles
namespace RenewableSelfRevision.Ensemble.Queue

/-- Each slot records if that pellet came from a marked change.
The list is in order of production. Overflow drops only new arrivals. -/
abbrev Event := Supply.Flag × Bool
def marked (a : Event) : Bool := a.1.1 && a.1.2 && a.2
def stock (w : List Bool) := w.count true
def rest (w : List Bool) (a : Event) := if a.1.1 then w.tail else w
def enqueue (M : ℕ) (w : List Bool) (a : Event) :=
  if a.1.2 && (rest w a).length < M then rest w a ++ [marked a] else rest w a
def taken (w : List Bool) (a : Event) := (a.1.1 && w.headD false).toNat

theorem one {M : ℕ} (w : List Bool) (a : Event) (h : w.length ≤ M)
    (hu : take w.length a.1 = offer a.1) :
    (enqueue M w a).length = after M w.length a.1 ∧
    taken w a + stock (enqueue M w a) = stock w + (marked a).toNat := by
  obtain ⟨⟨f,s⟩,j⟩ := a
  cases w with
  | nil =>
    cases f <;> cases s <;> cases j <;>
      simp [enqueue,taken,stock,marked,rest,after,refill,offer,take] at hu ⊢
    all_goals try split_ifs
    all_goals try simp
    all_goals omega
  | cons r w =>
    cases r <;> cases f <;> cases s <;> cases j <;>
      simp [enqueue,taken,stock,marked,rest,after,refill,offer,take] at h hu ⊢
    all_goals try split_ifs
    all_goals try simp
    all_goals omega

def paid (M : ℕ) : List Bool → List Event → ℕ
  | _,[] => 0
  | w,a::t => taken w a + paid M (enqueue M w a) t

def left (M : ℕ) : List Bool → List Event → List Bool
  | w,[] => w
  | w,a::t => left M (enqueue M w a) t

def changes (t : List Event) := (t.map fun a => (marked a).toNat).sum

theorem conservation {M : ℕ} (w : List Bool) (t : List Event) (h : w.length ≤ M)
    (hu : noMiss M w.length (t.map Prod.fst)) :
    (left M w t).length ≤ M ∧ (left M w t).length = finish M w.length (t.map Prod.fst) ∧
      paid M w t + stock (left M w t) = stock w + changes t := by
  induction t generalizing w with
  | nil => simp [left,paid,changes,finish,h]
  | cons a t ih =>
    rw [noMiss,List.map_cons,uses,offers] at hu
    have he := uses_le (M:=M) (after M w.length a.1) (t.map Prod.fst)
    have hh : take w.length a.1 ≤ offer a.1 := min_le_right ..
    obtain ⟨hl,hs⟩ := one w a h (by omega)
    have he' : (enqueue M w a).length ≤ M := hl.le.trans (min_le_left ..)
    obtain ⟨h₁,h₂,h₃⟩ := ih (enqueue M w a) he' (by rw [noMiss,hl];omega)
    rw [left,paid,List.map_cons,finish,←hl]
    refine ⟨h₁,h₂,?_⟩
    simp only [changes,List.map_cons,List.sum_cons] at *
    omega

theorem frequent {M m n : ℕ} (w : List Bool) (t : List Event) (h : w.length ≤ M)
    (hu : noMiss M w.length (t.map Prod.fst))
    (hm : 0 < m) (hM : 2*m*M ≤ n) (ht : n/m < changes t) :
    n/(2*m) < paid M w t := by
  obtain ⟨hl,_,he⟩ := conservation w t h hu
  have hh : stock (left M w t) ≤ M := List.count_le_length.trans hl
  have h₀ : M ≤ n/(2*m) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have h₁ : 2*(n/(2*m)) ≤ n/m :=
    (Nat.le_div_iff_mul_le hm).mpr (by linarith [Nat.div_mul_le_self n (2*m)])
  omega

end RenewableSelfRevision.Ensemble.Queue
