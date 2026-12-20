import RenewableSelfRevision.GraphAudit.Rounds
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

namespace Use

structure Clocks (S : Type) where
  rate : Op S → ℝ
  nonneg : ∀ i, 0 ≤ rate i
  other : UnitState S → ℝ
  side : ∀ a, 0 ≤ other a

def panel (S : Type) [Fintype S] : Finset (Op S) :=
  {.credit,.serve,.turn,.base} ∪ univ.image Op.decay ∪
    (univ ×ˢ univ).image (fun x => Op.mend x.1 x.2)
theorem listed (i : Op S) : i ∈ panel S := by
  cases i <;> simp [panel]

def force (d : Law S) (v : Clocks S) (z : Bool) (a : UnitState S) (i : Op S) :=
  if accepts d z a i then v.rate i else 0
def total (d : Law S) (v : Clocks S) (z : Bool) (a : UnitState S) :=
  v.other a + ∑ j ∈ panel S, force d v z a j
def chance (d : Law S) (v : Clocks S) (z : Bool) : UnitState S → List (Op S) → ℝ
  | _, [] => 1
  | a,j::u => force d v z a j / total d v z a * chance d v z (next d a j) u

variable {d : Law S} {a b : UnitState S} {z : Bool} {v : Clocks S}
theorem sum_rate (d : Law S) (v : Clocks S) (z : Bool) (a : UnitState S) :
    (∑ j ∈ panel S, force d v z a j / total d v z a) + v.other a / total d v z a ≤ 1 := by
  rw [←sum_div,←add_div,add_comm]
  exact div_self_le_one _

theorem positive {u : List (Op S)} (ht : Trace d z a u b) (h : ∀ j ∈ u, 0 < v.rate j) :
    0 < chance d v z a u := by
  induction ht with
  | empty => simp [chance]
  | @more a b u j _ he _ ih =>
    have hj : 0 < force d v z a j := by rw [force,if_pos he]; exact h j (by simp)
    have hh (i : Op S) : 0 ≤ force d v z a i := by
      unfold force; split; exact v.nonneg _; exact le_rfl
    have hu : 0 < total d v z a := hj.trans_le
      ((single_le_sum (f:=force d v z a) (fun i _ => hh i) (listed j)).trans
        (le_add_of_nonneg_left (v.side a)))
    rw [chance]
    exact mul_pos (div_pos hj hu) (ih (fun l hl => h l (List.mem_cons_of_mem j hl)))

theorem lose (i : S) (z : Bool) (h : repair d.g i) (hn : ∃ t, t ≠ i) :
    ∃ j, Trace d z (beginAt d z) [.decay i,.mend j i] (beginAt d z) := by
  obtain ⟨j,hj,hij⟩ := h
  obtain ⟨t,ht⟩ := hn
  haveI : Nonempty S := ⟨t⟩
  have he := d.paid.trans d.fits
  refine ⟨j,.more ⟨he,univ_nonempty⟩ (mem_univ i)
      (.more ⟨he,t,show t ∈ univ.erase i by simp [ht]⟩ ⟨rfl,hj,notMem_erase _ _,hij⟩ ?_)⟩
  simp only [next,beginAt,whole,insert_erase (mem_univ _)]
  exact .empty ⟨he,univ_nonempty⟩

end Use

end RenewableSelfRevision.GraphAudit
