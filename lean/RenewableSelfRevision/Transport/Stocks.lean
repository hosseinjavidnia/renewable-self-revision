import RenewableSelfRevision.Transport.Routes

/-! Operational semantics of a single carried list and of all ports. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport
open Markov Markov.Law Reserve
open scoped Classical

def remaining (B s : ℝ) (w : List ℝ) := B - run (B-s) w

theorem remaining_le {B s : ℝ} (hs : s ≤ B) (w : List ℝ) :
    remaining B s w ≤ s - w.sum := by
  have hh := ((run_le (sub_nonneg.mpr hs) w _).mp (le_refl _)).1
  unfold remaining
  linarith

theorem remaining_cap {B s : ℝ} (hs : s ≤ B) (w : List ℝ) : remaining B s w ≤ B :=
  sub_le_self _ (end_nonneg (sub_nonneg.mpr hs) _)

theorem funded_bounds {B s : ℝ} {w : List ℝ} (h : funded B s w) : 0 ≤ s ∧ s ≤ B := by
  cases w <;> simp only [funded] at h <;> tauto

theorem funded_prefix {B s : ℝ} {w : List ℝ} (h : funded B s w) (n : ℕ) :
    (w.take n).sum ≤ s := by
  have hh := (paid_join B s (w.take n) (w.drop n)).mp (by rwa [List.take_append_drop])
  have hs := (funded_bounds h).2
  have hk := (funded_iff (B := B) (sub_nonneg.mpr hs) (w.take n)).mp
    (by rw [sub_sub_cancel]; exact hh.1)
  have he := ((run_le (sub_nonneg.mpr hs) _ _).mp
    (hk (w.take n) [] (List.append_nil _).symm)).1
  linarith

theorem suffix_lower {B s m K : ℝ}
    (hs : s ≤ B) (hm : m ≤ s) (hB : m + K ≤ B) (w : List ℝ)
    (hk : ∀ n, |(w.take n).sum| ≤ K) : m - w.sum ≤ remaining B s w := by
  unfold remaining
  rw [le_sub_comm,run_le (sub_nonneg.mpr hs)]
  constructor
  · linarith
  · intro u v huv
    have hh := (abs_le.mp (hk u.length)).1
    rw [huv,List.take_left] at hh
    rw [huv,List.sum_append]
    linarith

theorem funded_of_guard {B s m K : ℝ} (hs : s ≤ B) (hm : m ≤ s)
    (hB : m + K ≤ B) (w : List ℝ) (hk : ∀ n, |(w.take n).sum| ≤ K)
    (hg : ∀ n, (w.take n).sum ≤ m) : funded B s w := by
  have hi := funded_iff (B := B) (sub_nonneg.mpr hs) w
  rw [sub_sub_cancel] at hi
  apply hi.mpr
  intro u v huv
  rw [run_le (sub_nonneg.mpr hs)]
  have hu := hg u.length
  rw [huv,List.take_left] at hu
  constructor
  · linarith
  · intro a b hab
    have ha := (abs_le.mp (hk a.length)).1
    rw [huv,hab,List.append_assoc,List.take_left] at ha
    rw [hab,List.sum_append] at hu
    linarith

namespace Routes
variable {S A V : Type*} [Fintype A] {Q : Law S A} (R : Routes Q V)

def paidEdge (B : ℝ) (i : S) (x : V → ℝ) (a : A) :=
  ∀ v, funded B (x v) (R.use i a v)

def advance (B : ℝ) (i : S) (x : V → ℝ) (a : A) (v : V) :=
  match R.prev i a v with
  | none => min B (R.load i a v)
  | some u => remaining B (x u) (R.use i a u)

def paid (B : ℝ) (i : S) (x : V → ℝ) : List A → Prop
  | [] => True
  | a::w => R.paidEdge B i x a ∧ paid B (Q.dest i a) (R.advance B i x a) w

def finish (B : ℝ) (i : S) (x : V → ℝ) : List A → (V → ℝ)
  | [] => x
  | a::w => finish B (Q.dest i a) (R.advance B i x a) w

theorem paid_append (B : ℝ) (i : S) (x : V → ℝ) (v w : List A) :
    R.paid B i x (v++w) ↔ R.paid B i x v ∧ R.paid B (Q.last i v) (R.finish B i x v) w := by
  induction v generalizing i x with
  | nil => simp [paid,last,finish]
  | cons a v ih => rw [List.cons_append,paid,paid,last,finish,ih,and_assoc]

theorem finish_append (B : ℝ) (i : S) (x : V → ℝ) (v w : List A) :
    R.finish B i x (v++w) = R.finish B (Q.last i v) (R.finish B i x v) w := by
  induction v generalizing i x with
  | nil => rfl
  | cons a v ih => exact ih _ _

end Routes
end RenewableSelfRevision.Transport
