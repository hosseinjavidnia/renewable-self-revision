import RenewableSelfRevision.Sparse.Growth
import Mathlib.Data.Int.Interval

/-! Follow a lead through the swap. One label pays while the other
receives. An overflowing credit is legal. -/
noncomputable section
namespace RenewableSelfRevision.Remote
open Finset Filter Real
open scoped Classical Topology

abbrev Word := List Bool
def use (s : Bool) : ℤ := if s then 1 else -1
def update (x : ℤ) (s : Bool) := max 0 (x + use s)
def gate (B : ℕ) (x y : ℤ) := x ≤ B ∧ y ≤ B

def paid (B : ℕ) (x y : ℤ) : Word → Prop
  | [] => gate B x y
  | s::w => gate B x y ∧ paid B (update x s) (update y (!s)) w

def valid (B : ℕ) (z : ℤ) := 0 ≤ z ∧ z ≤ B
def confined (B : ℕ) (z : ℤ) : Word → Prop
  | [] => valid B z
  | s::w => valid B z ∧ confined B (z+use s) w

def pos (w : Word) (n : ℕ) := ((w.take n).map use).sum
def within (B : ℕ) (w : Word) := ∀ n m, pos w n - pos w m ≤ (B:ℤ)
def good (B : ℕ) := paid B 0 0

theorem use_neg (s : Bool) : use (!s) = -use s := by cases s <;> simp [use]

theorem initial {B : ℕ} {x y : ℤ} {w : Word} (h : paid B x y w) : gate B x y := by
  cases w
  · exact h
  exact h.1

theorem starting {B : ℕ} {z : ℤ} {w : Word} (h : confined B z w) : valid B z := by
  cases w
  · exact h
  exact h.1

theorem interval_to_paid {B : ℕ} {x y z : ℤ} {w : Word}
    (h : confined B z w) (hx : x ≤ z) (hy : z ≤ (B:ℤ)-y) : paid B x y w := by
  induction w generalizing x y z with
  | nil =>
    simp only [confined,valid] at h
    simp only [paid,gate]
    omega
  | cons s w ih =>
    rw [confined] at h
    obtain ⟨hl,hu⟩ := h.1
    obtain ⟨h1,h2⟩ := starting h.2
    exact ⟨⟨by omega,by omega⟩,ih h.2 (by unfold update; omega)
      (by rw [update,use_neg]; omega)⟩

theorem paid_to_interval {B : ℕ} {x y : ℤ} {w : Word} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : x + y ≤ B) (h : paid B x y w) :
    ∃ z, x ≤ z ∧ z ≤ (B:ℤ)-y ∧ confined B z w := by
  induction w generalizing x y with
  | nil => exact ⟨x,le_rfl,by omega,⟨hx,by omega⟩⟩
  | cons s w ih =>
    rw [paid] at h
    have hh := initial h.2
    have hs : update x s + update y (!s) ≤ B := by
      unfold gate update at hh
      unfold update
      rw [use_neg] at hh ⊢
      omega
    obtain ⟨z,hx',hy',hz⟩ := ih (le_max_left _ _) (le_max_left _ _) hs h.2
    rw [use_neg] at hy'
    refine ⟨z-use s,by omega,by omega,⟨⟨by omega,by omega⟩,?_⟩⟩
    rwa [sub_add_cancel]

theorem interval_iff (B : ℕ) (w : Word) :
    good B w ↔ ∃ z ∈ Icc (0:ℤ) B, confined B z w := by
  constructor
  · intro h
    obtain ⟨z,hz,hz',hh⟩ := paid_to_interval le_rfl le_rfl (by omega) h
    exact ⟨z,mem_Icc.mpr ⟨hz,by omega⟩,hh⟩
  rintro ⟨z,hz,hh⟩
  obtain ⟨hl,hu⟩ := mem_Icc.mp hz
  exact interval_to_paid hh hl (by omega)

theorem confined_iff (B : ℕ) (w : Word) (z : ℤ) :
    confined B z w ↔ ∀ n, valid B (z + pos w n) := by
  induction w generalizing z with
  | nil => simp [confined,pos]
  | cons s w ih =>
    rw [confined,ih]
    constructor
    · rintro ⟨h,hh⟩ (_|n)
      · simpa [pos] using h
      simpa [pos,add_assoc] using hh n
    intro h
    exact ⟨by simpa [pos] using h 0,fun n => by simpa [pos,add_assoc] using h (n+1)⟩

theorem range_iff (B : ℕ) (w : Word) : good B w ↔ within B w := by
  rw [interval_iff]
  constructor
  · rintro ⟨z,_,hz⟩ n m
    obtain ⟨_,h1⟩ := (confined_iff _ _ _).mp hz n
    obtain ⟨h2,_⟩ := (confined_iff _ _ _).mp hz m
    omega
  intro h
  obtain ⟨i,_,hi⟩ := exists_min_image (range (w.length+1)) (pos w) ⟨0,by simp⟩
  have hh (n : ℕ) : pos w i ≤ pos w n := by
    rcases le_total n w.length with hn|hn
    · exact hi n (mem_range.mpr (by omega))
    simpa [pos,List.take_of_length_le hn] using hi w.length (mem_range.mpr (by omega))
  have hs : ∀ n, valid B (-pos w i + pos w n) := by
    intro n
    specialize h n i
    specialize hh n
    unfold valid
    omega
  have hz : valid B (-pos w i) := by simpa [pos] using hs 0
  exact ⟨_,mem_Icc.mpr hz,(confined_iff _ _ _).mpr hs⟩

end RenewableSelfRevision.Remote
