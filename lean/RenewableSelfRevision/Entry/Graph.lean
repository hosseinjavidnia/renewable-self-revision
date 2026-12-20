import RenewableSelfRevision.Markov.History
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp

/-! Positive successful edges of an arbitrary finite graph. Edges remain
distinct even at common source, destination and mark. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov
open scoped Topology Classical

structure Graph (S E : Type*) where
  src : E → S
  dst : E → S
  p : E → ℝ
  pos : ∀ e, 0 < p e

namespace Graph
variable {S E : Type*} (G : Graph S E)

def last (i : S) : List E → S
  | [] => i
  | e::w => last (G.dst e) w

def valid (i : S) : List E → Prop
  | [] => True
  | e::w => G.src e = i ∧ valid (G.dst e) w

def walk (i j : S) (w : List E) := G.valid i w ∧ G.last i w = j
def reaches (i j : S) := ∃ w, G.walk i j w
def same (i j : S) := G.reaches i j ∧ G.reaches j i

theorem last_append (i : S) (v w : List E) :
    G.last i (v++w) = G.last (G.last i v) w := by
  induction v generalizing i <;> simp [last, *]

theorem valid_append (i : S) (v w : List E) :
    G.valid i (v++w) ↔ G.valid i v ∧ G.valid (G.last i v) w := by
  induction v generalizing i <;> simp [last,valid,and_assoc, *]

variable {G} {i j k : S} {v w : List E}

theorem walk.join (hv : G.walk i j v) (hw : G.walk j k w) :
    G.walk i k (v++w) := by
  rw [walk,valid_append,last_append,hv.2]
  exact ⟨⟨hv.1,hw.1⟩,hw.2⟩

theorem walk.split (h : G.walk i k (v++w)) :
    G.walk i (G.last i v) v ∧ G.walk (G.last i v) k w := by
  rw [walk,valid_append,last_append] at h
  exact ⟨⟨h.1.1,rfl⟩,h.1.2,h.2⟩

theorem walk.nil (G : Graph S E) (i : S) : G.walk i i [] := ⟨trivial,rfl⟩

theorem reaches.refl (G : Graph S E) (i : S) : G.reaches i i := ⟨[],walk.nil G i⟩

theorem reaches.step (G : Graph S E) (e : E) : G.reaches (G.src e) (G.dst e) :=
  ⟨[e],⟨rfl,trivial⟩,rfl⟩

theorem reaches.trans (h : G.reaches i j) (h' : G.reaches j k) : G.reaches i k := by
  obtain ⟨_,hv⟩ := h
  obtain ⟨_,hw⟩ := h'
  exact ⟨_,hv.join hw⟩

theorem same.refl (G : Graph S E) (i : S) : G.same i i :=
  ⟨reaches.refl G i,reaches.refl G i⟩

theorem same.trans (h : G.same i j) (h' : G.same j k) : G.same i k :=
  ⟨h.1.trans h'.1,h'.2.trans h.2⟩

theorem same.symm (h : G.same i j) : G.same j i := ⟨h.2,h.1⟩

def tally (w : List E) (e : E) : ℕ := w.count e

def count (w : List E) (e : E) := (tally w e : ℝ)

def product (p : E → ℝ) (w : List E) := (w.map p).prod

theorem product_append (p : E → ℝ) (v w : List E) :
    product p (v++w) = product p v * product p w := by simp [product]

theorem product_nn (p : E → ℝ) (h : ∀ e, 0 ≤ p e) (w : List E) : 0 ≤ product p w := by
  induction w with
  | nil => simp [product]
  | cons e w ih => exact mul_nonneg (h e) ih

theorem product_pos (G : Graph S E) (w : List E) : 0 < product G.p w := by
  induction w with
  | nil => simp [product]
  | cons e w ih => exact mul_pos (G.pos e) ih

theorem product_pos_iff (p : E → ℝ) (h : ∀ e, 0 ≤ p e) (w : List E) :
    0 < product p w ↔ ∀ e ∈ w, 0 < p e := by
  induction w with
  | nil => simp [product]
  | cons e w ih =>
    change 0 < p e * product p w ↔ _
    rw [List.forall_mem_cons,←ih]
    exact ⟨fun h0 => ⟨pos_of_mul_pos_left h0 (product_nn p h w),pos_of_mul_pos_right h0 (h e)⟩,
      fun h0 => mul_pos h0.1 h0.2⟩

theorem count_cons (e : E) (w : List E) (a : E) :
    count (e::w) a = count w a + if e=a then 1 else 0 := by
  by_cases h : e=a <;> simp [count,tally,h]

theorem count_append (v w : List E) : count (v++w) = count v + count w := by
  funext e
  simp [count,tally]

theorem count_nn (w : List E) (e : E) : 0 ≤ count w e := Nat.cast_nonneg _

theorem count_pos (w : List E) (e : E) : 0 < count w e ↔ e ∈ w := by simp [count,tally]

theorem count_bound (w : List E) (e : E) : count w e ≤ (w.length : ℝ) :=
  Nat.cast_le.mpr (List.count_le_length ..)

variable [Fintype E]

theorem count_sum (w : List E) : ∑ e, count w e = (w.length:ℝ) := by
  induction w <;> simp [count_cons,sum_add_distrib, *,show count ([] : List E) = 0 by
    funext; simp [count,tally]]

theorem log_product (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (w : List E) (h : ∀ e ∈ w, 0 < p e) :
    log (product p w) = ∑ e, count w e * log (p e) := by
  induction w with
  | nil => simp [product,count,tally]
  | cons e w ih =>
    have hh := List.forall_mem_cons.mp h
    have hp' : 0 < product p w := (product_pos_iff p hp w).mpr hh.2
    change log (p e * product p w) = _
    rw [log_mul hh.1.ne' hp'.ne',ih hh.2]
    simp [count_cons,add_mul,sum_add_distrib,ite_mul,add_comm]

end Graph
end RenewableSelfRevision.Entry
