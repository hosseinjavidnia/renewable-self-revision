import RenewableSelfRevision.Founding.Start
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open Finset
def pay (E : Set d.Ω) (V : d.Ω → ℝ) :=
  ∑ w, (if w ∈ E then d.μ.real {w} else 0)*V w

theorem atoms (E : Set d.Ω) :
    (∑ w, if w ∈ E then d.μ.real {w} else 0) = d.μ.real E := by
  let G (w : d.Ω) := if w ∈ E then ({w}:Set d.Ω) else ∅
  have he : (⋃ w, G w) = E := by ext w; simp [G,Set.mem_ite_empty_right]
  have hp : Pairwise (Function.onFun Disjoint G) := by
    intro w v hw
    exact (Set.disjoint_singleton.mpr hw).mono
      (by unfold G; split <;> simp) (by unfold G; split <;> simp)
  have ht := measureReal_iUnion_fintype (μ:=d.μ) hp (fun _ => d.legal_event _)
  rw [he] at ht
  exact (sum_congr rfl fun w _ => by unfold G;split <;> simp).trans ht.symm

theorem fixed (E : Set d.Ω) (a : ℝ) :
    d.pay E (fun _ => a) = d.μ.real E*a := by rw [pay,←sum_mul,d.atoms]

theorem between {E : Set d.Ω} {V : d.Ω → ℝ} {a b : ℝ}
    (h : ∀ w ∈ E, V w ∈ Icc a b) :
    d.pay E V ∈ Icc (d.μ.real E*a) (d.μ.real E*b) := by
  rw [←d.fixed,←d.fixed]
  constructor
  · apply sum_le_sum;intro w _
    split
    · exact mul_le_mul_of_nonneg_left (h w ‹_›).1 measureReal_nonneg
    simp
  · apply sum_le_sum;intro w _
    split
    · exact mul_le_mul_of_nonneg_left (h w ‹_›).2 measureReal_nonneg
    simp

theorem cover_event {E G : Set d.Ω} {V : d.Ω → ℝ} {a : ℝ}
    (hs : E ⊆ G) (h : ∀ w ∈ E, a ≤ V w) (hv : ∀ w ∈ G, 0 ≤ V w) :
    d.μ.real E*a ≤ d.pay G V := by
  rw [←d.fixed]
  apply sum_le_sum
  intro w _
  by_cases hw : w ∈ E
  · rw [if_pos hw,if_pos (hs hw)]
    exact mul_le_mul_of_nonneg_left (h w hw) measureReal_nonneg
  rw [if_neg hw,zero_mul]
  split
  · exact mul_nonneg measureReal_nonneg (hv w ‹_›)
  simp

end RenewableSelfRevision.Recovery.Tape.Desk

