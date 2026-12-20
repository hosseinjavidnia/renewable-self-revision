import RenewableSelfRevision.Ensemble.Coincident
import RenewableSelfRevision.Formation.Transfer

open Real Set RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Ensemble.Information

def bit (a : ℝ) (b : Bool) := if b then a else 1-a

theorem bit_osc (a b : ℝ) :
    osc (bit a) (bit b) = |a-b| := by
  simp [osc,bit]
  rw [abs_sub_comm b a]
  ring

theorem catalytic {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    osc (bit (g*race 5)) (bit (g*race 3)) < 0.085 := by
  rw [bit_osc,←mul_sub,abs_mul,abs_of_nonneg hg.1,abs_of_pos (by linarith [paired.2.2.2.1])]
  have hh : race 5 - race 3 < 0.085 := by
    linarith [(race_bounds (j:=5) (by norm_num)).2,(race_bounds (j:=3) le_rfl).1]
  exact (mul_le_of_le_one_left (by linarith [paired.2.2.2.1]) hg.2).trans_lt hh

theorem routing_bit {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    osc (bit (g*routing 1)) (bit (g*routing (-1))) ≤ 0.9 := by
  rw [bit_osc,lottery.1,lottery.2,abs_le]
  constructor <;> linarith [hg.1,hg.2]

theorem single {L d : ℝ} (hl : L ≤ 1) :
    (d ≤ 0.085 → 0.001+(0.819+0.737)*L/2+(0.819-0.737)*d/2 < 0.783) ∧
    (d ≤ 0.90 → 0.001+(0.95+0.05)*L/2+(0.95-0.05)*d/2 ≤ 0.906) ∧
    0.783 < 0.999 * 0.999 * Plant.catalyst.lower ∧
    0.906 < 0.999 * 0.999 * Plant.exchange.lower := by
  norm_num [Plant.lower]
  constructor <;> intro <;> linarith

/-- Under an unmatched chemical tip a whole-service bit can itself
signal the load. This is outside the repair-only lottery. -/
theorem whole {a b : ℝ} (ha : 0.794 ≤ a) (hb : b ≤ 0.001) :
    0.79 < osc (bit a) (bit b) := by
  rw [bit_osc]
  linarith [le_abs_self (a-b)]

theorem revealing {H J d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    best H J d 0 + best H J 0 d + best H J (1-d) (1-d) =
      (H+J)/2+(H-J)*d/2 ∧
    (choose H J d 0 1 + choose H J 0 d 0 + choose H J (1-d) (1-d) 1) =
      (H+J)/2+(H-J)*d/2 := by
  constructor
  · simp [best,abs_of_nonneg hd.1];ring
  unfold choose;ring

end RenewableSelfRevision.Ensemble.Information
