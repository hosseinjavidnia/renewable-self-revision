import RenewableSelfRevision.Recovery.Alarm
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

open RenewableSelfRevision.Predictor

abbrev Pairing := Bool × Bool × Bool
def prob (i : Plant) (C : ℝ) (b : Bool) (x : Pairing) :=
  weight (1/2) x.1 * weight (value i C b x.1) x.2.1 *
    weight (value i C b (!x.1)) x.2.2
def count (x : Pairing) : ℤ :=
  if x.1 then (if x.2.1 then 1 else 0) - (if x.2.2 then 1 else 0)
  else (if x.2.2 then 1 else 0) - (if x.2.1 then 1 else 0)

def pairs (hs : C ∈ survival i) (b : Bool) : Commit.Device where
  S := Pairing
  outcomes := inferInstance
  p := prob i C b
  v x := count x
  ok := by
    constructor
    · obtain ⟨hl,hu,hl',hu',_⟩ := tests hs
      have hh (a j : Bool) : 0 ≤ weight (value i C b a) j := by
        unfold weight value
        split_ifs <;>linarith
      exact fun _ => mul_nonneg (mul_nonneg (by unfold weight;split <;> norm_num)
        (hh _ _)) (hh _ _)
    simp [Fintype.sum_prod_type,prob,weight]
    ring
  signed := by
    rintro ⟨_|_,_|_,_|_⟩ <;>norm_num [count]

theorem mean (hs : C ∈ survival i) (b : Bool) :
    (pairs hs b).value = sign b * (agree i C-oppose i C) := by
  rw [←paired_diff]
  simp [Commit.Device.value,pairs,expectation,Fintype.sum_prod_type,prob,weight,count]
  ring

def report (w : Fin n → Pairing) := (n:ℤ) ≤ 24*∑ j, count (w j)
theorem implemented (hs : C ∈ survival i) (b : Bool) (hn : 0 < n) (w : Fin n → Pairing) :
    report w ↔ 1/24 ≤ (pairs hs b).average w := by
  rw [Commit.Device.average,le_div_iff₀ (by positivity)]
  change _ ↔ 1/24 * (n:ℝ) ≤ ∑ j,(count (w j):ℝ)
  unfold report
  rw [←Int.cast_le (R:=ℝ)]
  push_cast
  constructor <;>intro h <;>linarith

theorem bounded (w : Fin n → Pairing) (j : ℕ) :
    |∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j), count (w k)| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hh (k : Fin n) : |count (w k)| ≤ 1 := by
    rcases w k with ⟨_|_,_|_,_|_⟩ <;>norm_num [count]
  refine (Finset.sum_le_sum (fun k _ => hh k)).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Finset.card_filter_le _ _ |>.trans_eq (by simp)

theorem enough (hs : C ∈ survival i) (b : Bool) (hn : precise τ α ε n) :
    let D := pairs hs b
    1-ε/8 < ∑ w : Fin n → Pairing, if (report w ↔ b = true) then D.probability w else 0 := by
  intro D
  refine lt_of_lt_of_le ?_ ((D.concentration hn.1 (r:=separation)
    (by norm_num [separation])).trans ?_)
  · rw [exp_neg,←div_eq_mul_inv]
    linarith [hn.2.2]
  apply Finset.sum_le_sum
  intro w _
  have hh : 0 ≤ D.probability w := (D.normalized n).nn w
  have he : D.value = sign b * (agree i C-oppose i C) := mean hs b
  have hd := (tests hs).2.2.2.2.1
  split
  · rename_i h
    have hc : report w ↔ b = true := by
      rw [implemented hs b hn.1]
      change 1/24 ≤ D.average w ↔ _
      rw [he,abs_le] at h
      cases b <;>simp [sign,separation] at h ⊢ <;>linarith [h.1,h.2]
    rw [if_pos hc]
  split <;>first | assumption | exact le_rfl

end RenewableSelfRevision.Recovery
