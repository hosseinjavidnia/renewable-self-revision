import RenewableSelfRevision.Recovery.Witness
import Mathlib.Tactic.DeriveFintype
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape

inductive Guard
  | live | supply | monitor | stage | quiet | execute | mount | support
  | disposal | apparatus | reload | paperwork | proof
  deriving Fintype, DecidableEq

inductive Port (n : ℕ)
  | comparison | slopes | training | validation | contact | race | setting | tip
  | gate (g : Guard) | receipt (j : Fin n)
  deriving Fintype, DecidableEq

def auxiliary : Plant → ℝ
  | .catalyst => race 3/race 5
  | .exchange => routing (-1)/routing 1

theorem aux_ok (i : Plant) : auxiliary i ∈ Icc (0:ℝ) 1 := by
  cases i with
  | exchange => norm_num [auxiliary,lottery.1,lottery.2]
  | catalyst =>
    have hh := (race_bounds (j:=3) (by norm_num)).1
    have hl := paired.2.2.2.1
    have hu : 0 < race 5 := by linarith
    exact ⟨div_nonneg (by linarith) hu.le,(div_le_one hu).mpr (by linarith)⟩

theorem terminal_ok (hs : C ∈ survival i) :
    i.compulsory*C ∈ Icc i.ideal i.compulsory ∧
    i.compulsory*C ∈ Icc (0:ℝ) 1 := by
  have hh : 0 < i.compulsory :=
    (i.bounds.1.trans i.bounds.2.1).trans
      ((i.bounds.2.2.1).trans_le (by
        cases i <;>norm_num [Plant.ideal,Plant.compulsory,lottery.1]
        linarith [paired.1]))
  have hi : C ≤ 1 := by cases i <;>exact hs.2
  have hl : i.ideal ≤ i.compulsory*C := by
    cases i <;>exact mul_le_mul_of_nonneg_left hs.1.le hh.le
  have h := mul_le_of_le_one_right hh.le hi
  obtain ⟨hp,hq,hw,hv,hu,_⟩ := i.bounds
  exact ⟨⟨hl,h⟩,by constructor <;>linarith⟩

structure Desk (i : Plant) (n : ℕ) (ε α τ : ℝ) where
  small : ε ∈ Ioc (0:ℝ) 0.0000001
  share : α ∈ Ioc (0:ℝ) (ε/32)
  count : precise τ α ε n
  offset : ℚ
  gauge : Gauge.Good offset
  sharp : radius α n < 0.002*offset
  fresh : radius α n < 0.009
  upper : JointLearning.rad α n < 0.009
  panel : ℝ
  panel_ok : panel ∈ survival i
  final : ℝ
  final_ok : final ∈ survival i
  socket : Bool → ℝ
  socket_ok : ∀ b, socket b ∈ Icc (0:ℝ) 1
  productive : 1-ε/8 ≤ socket true
  lossRatio : ℝ
  registered : lossRatio ∈ Icc (0:ℝ) 1
  clocks : Guard → ℝ
  clock : ∀ g, clocks g ∈ Icc (1-ε/32) 1
  pilot : Fin n → ℝ
  pilot_ok : ∀ j, pilot j ∈ Icc (1-ε/(32*(n+1))) 1

namespace Desk
variable (d : Desk i n ε α τ)

include d in theorem legal : α ∈ Ioc (0:ℝ) 1 := ⟨d.share.1,by linarith [d.share.2,d.small.2]⟩

theorem runs (g : Guard) : d.clocks g ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [(d.clock g).1,d.small.2],(d.clock g).2⟩

theorem reads (j : Fin n) : d.pilot j ∈ Icc (0:ℝ) 1 := by
  have h : ε/(32*((n:ℝ)+1)) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [d.small.2, Nat.cast_nonneg (α:=ℝ) n])
  exact ⟨by linarith [(d.pilot_ok j).1],(d.pilot_ok j).2⟩

def book : Bool × Port n → Slot
  | (b,.comparison) => series (pairs d.panel_ok b) n
  | (b,.slopes) => series (Gauge.meter d.panel_ok d.gauge b) n
  | (b,.training) => series (pairs d.panel_ok b) n
  | (b,.validation) => series (loss d.panel_ok b) n
  | (b,.contact) => bit (d.socket_ok b)
  | (_,.race) => bit (terminal_ok d.final_ok).2
  | (_,.setting) => bit (aux_ok i)
  | (_,.tip) => bit d.registered
  | (_,.gate g) => bit (d.runs g)
  | (_,.receipt j) => bit (d.reads j)

abbrev Ω := Draw d.book
abbrev μ := sequence d.book

end Desk
end Tape
end RenewableSelfRevision.Recovery
