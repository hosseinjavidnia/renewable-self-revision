import RenewableSelfRevision.Entry.Types
import Mathlib.Analysis.Normed.Module.Basic

/-! A realized entry fixes the start, graph and terminal test. The mark
map on frequencies can in particular be the vector of linear totals. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {S E X : Type*}

structure Ticket (S E X : Type*) [Fintype E] [NormedAddCommGroup X] where
  graph : Graph S E
  start : S
  terminal : S → ℝ
  prob : ∀ i, 0 ≤ terminal i ∧ terminal i ≤ 1
  mark : (E → ℝ) → X
  continuous : Continuous mark
  bill : X

namespace Graph
variable (G : Graph S E) (i : S) (w : List E)

def visits (j : S) := ∃ k ≤ w.length, G.same (G.last i (w.take k)) j

theorem visits_src (hv : G.valid i w) {e : E} (he : e ∈ w) : G.visits i w (G.src e) := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem he
  have hh : G.src e = G.last i u := ((G.valid_append ..).mp hv).2.1
  exact ⟨u.length,by simp,by rw [List.take_left,hh]; exact same.refl _ _⟩

variable [Fintype E]

theorem count_balance (hv : G.valid i w) (j : S) :
    G.incoming (count w) j - G.out (count w) j =
      (if G.last i w = j then 1 else 0) - (if i = j then 1 else 0) := by
  induction w generalizing i with
  | nil => simp [incoming,out,last,count,tally]
  | cons e w ih =>
    rw [valid] at hv
    have hh (f : E → S) :
        (∑ a, if f a = j then count (e::w) a else 0) =
        (∑ a, if f a = j then count w a else 0) + if f e = j then 1 else 0 := by
      have he (a : E) : (if f a = j then count (e::w) a else 0) =
          (if f a = j then count w a else 0) + if e=a then (if f e=j then 1 else 0) else 0 := by
        by_cases h : e=a <;> by_cases k : f a=j <;> simp [count_cons,h,k]
      simp_rw [he,sum_add_distrib]
      simp
    rw [incoming,out,hh,hh,hv.1,last]
    have h := ih (G.dst e) hv.2
    unfold incoming out at h
    linarith

theorem freq_balance (hv : G.valid i w) (j : S) :
    |G.incoming (freq w) j - G.out (freq w) j| ≤ 1/(w.length:ℝ) := by
  have hh (f : E → S) : (∑ a, if f a=j then freq w a else 0) =
      (∑ a, if f a=j then count w a else 0) / w.length := by
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : f a=j <;> simp [freq,h]
  rw [incoming,out,hh,hh,←sub_div]
  change |(G.incoming (count w) j - G.out (count w) j) / _| ≤ _
  rw [G.count_balance i w hv j,abs_div,abs_of_nonneg (Nat.cast_nonneg w.length : (0:ℝ) ≤ w.length)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  split_ifs <;> norm_num

end Graph

namespace Ticket
variable [Fintype E] [NormedAddCommGroup X] (T : Ticket S E X)

def witness (M a : ℕ) (x : E → ℝ) :=
  ∃ w, T.graph.valid T.start w ∧ 0 < T.terminal (T.graph.last T.start w) ∧
    Nat.ModEq M w.length a ∧ ∀ e, 0 < x e → T.graph.visits T.start w (T.graph.src e)

def allowed (M a : ℕ) (C : Set X) (x : E → ℝ) :=
  T.graph.Flow x ∧ T.witness M a x ∧ T.mark x ∈ C

theorem witness_freq (M a : ℕ) (w : List E)
    (hv : T.graph.valid T.start w) (he : 0 < T.terminal (T.graph.last T.start w))
    (ha : Nat.ModEq M w.length a) : T.witness M a (freq w) :=
  ⟨w,hv,he,ha,fun e h => T.graph.visits_src T.start w hv ((freq_pos w e).mp h)⟩

variable [NormedSpace ℝ X]

def measured (w : List E) := T.mark (freq w) + (w.length : ℝ)⁻¹ • T.bill
def accepts (C : Set X) (ε : ℝ) (w : List E) :=
  0 < T.terminal (T.graph.last T.start w) ∧ ∃ y ∈ C, dist (T.measured w) y ≤ ε

def words (C : Set X) (ε : ℝ) (n : ℕ) := T.graph.contains T.start n (T.accepts C ε)

def value (w : List E) := product T.graph.p w * T.terminal (T.graph.last T.start w)
def mass (C : Set X) (ε : ℝ) (n : ℕ) := ∑ w ∈ T.words C ε n, T.value w

theorem mem_words {C : Set X} {ε : ℝ} {w : List E} {n : ℕ} :
    w ∈ T.words C ε n ↔ w.length = n ∧ T.graph.valid T.start w ∧ T.accepts C ε w := by
  simp [words,contains]

omit [NormedSpace ℝ X] in
theorem value_nn (w : List E) : 0 ≤ T.value w :=
  mul_nonneg (T.graph.product_pos w).le (T.prob _).1

theorem mass_nn (C : Set X) (ε : ℝ) (n : ℕ) : 0 ≤ T.mass C ε n :=
  sum_nonneg fun w _ => T.value_nn w

theorem mass_pos (C : Set X) (ε : ℝ) (n : ℕ) :
    0 < T.mass C ε n ↔ ∃ w, w.length = n ∧ T.graph.valid T.start w ∧ T.accepts C ε w := by
  constructor
  · intro h
    obtain ⟨w,hw,_⟩ := (sum_pos_iff_of_nonneg fun w _ => T.value_nn w).mp h
    exact ⟨w,T.mem_words.mp hw⟩
  · rintro ⟨w,hw,hv,ha⟩
    exact sum_pos' (fun w _ => T.value_nn w)
      ⟨w,T.mem_words.mpr ⟨hw,hv,ha⟩,mul_pos (T.graph.product_pos _) ha.1⟩

theorem mass_exact (C : Set X) (n : ℕ) :
    0 < T.mass C 0 n ↔ ∃ w, w.length = n ∧ T.graph.valid T.start w ∧
      0 < T.terminal (T.graph.last T.start w) ∧ T.measured w ∈ C := by
  simp [mass_pos,accepts]

end Ticket
end RenewableSelfRevision.Entry
