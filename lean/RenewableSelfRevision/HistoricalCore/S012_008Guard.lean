import RenewableSelfRevision.HistoricalCore.S012_008_011
import RenewableSelfRevision.HistoricalCore.S012_005_006
import RenewableSelfRevision.HistoricalCore.H06

/-! S12.8–11. A panel carries one stored unit through the challenge.
It spends on the requested operation first and refills only afterwards.
A mild disturbance displaces the hardware without disabling its role. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Panels
open Real Set

/-- Starting with the store empty and the revision trigger disabled, the
two clamped modes differ on the fuel-uptake indicator. -/
def clampTest : Assay ℝ := ⟨True,1,0,1,1,Ports.ports 1 1 1,Ports.ports 1 0 1⟩

theorem certified : clampTest.tests (1/4) := by
  refine ⟨trivial,one_ne_zero,by norm_num [clampTest],by norm_num [clampTest],.inl ?_⟩
  rw [clampTest,Ports.alike _ zero_le_one zero_le_one]
  have h : exp (-1) ≤ 1/2 := by
    rw [exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [add_one_le_exp 1])
  simp only [one_mul,pow_one]
  linarith

def readings (a : Request) (filled : Bool) : Account :=
  ⟨1,(if filled then 1 else 0),0,0,(if a = .repair then 1 else 0),0,
    (if a = .flip then 1 else 0),0,0,0,(if filled then 1 else 0)⟩

theorem payment (a : Request) (ha : a ≠ .third) :
    Account.accepted (readings a) 1 ∧
    (readings a false).remaining = 0 ∧ (readings a true).remaining = 1 ∧
    (readings a true).repair + (readings a true).revision = 1 := by
  have h : Request.flip ≠ Request.repair := by decide
  cases a <;> norm_num [Account.accepted,Bool.forall_bool,Account.balance,Account.other,
    readings,h,Ne.symm h] at *

/-- One required onboard enabling role, retained at every cut along
a paid episode. Flexible devices may supply a larger genealogy. -/
def incumbent : Genealogy Unit := ⟨univ, fun _ _ => False⟩

theorem paidChange {ℓ : Bool} {x y : Panel} (hs : (machine ℓ false).step x .flip y) :
    x.1 ≠ y.1 ∧ InternalRevision clampTest (1/4) incumbent
      (fun _ : ℝ => {univ}) (readings .flip) 1 true ((machine ℓ false).step x .flip y) := by
  refine ⟨?_,hs,certified,(payment .flip (by decide)).1,zero_lt_one,?_⟩
  · rw [show y = (!x.1,ℓ) from hs.2]
    cases x.1 <;> simp
  exact fun _ => ⟨univ,rfl,univ_nonempty,fun _ _ => .start trivial⟩

/-- The sublethal displacement flag is separate from the active stock.
Its repair and the mode switch are both paid, with no change to the stock. -/
def displace (x : Panel) := (x,true)
def realign (s : Panel × Bool) := (s.1,false)

theorem diagnostic (x : Panel) :
    displace x ≠ (x,false) ∧ realign (displace x) = (x,false) ∧
    (machine true false).step x .repair x ∧ Account.accepted (readings .repair) 1 ∧
    left (displace x).1 = left x ∧ left (realign (displace x)).1 = left x :=
  ⟨by simp [displace],rfl,rfl,(payment .repair (by decide)).1,rfl,rfl⟩

theorem lossless (x y : Panel) (a : Request) (h : (machine true false).step x a y) :
    ∃ p : Stock, p.start = left x ∧ p.remaining = left y ∧
      p.retired = 0 ∧ p.restored = 0 ∧ p.disabled = 0 ∧ p.spill = 0 := by
  have hn : 0 ≤ left x := by unfold left;split <;> simp
  exact ⟨⟨left x,0,0,0,0,left x,by simp,hn,le_rfl,le_rfl⟩,
    rfl,(retained h).symm,rfl,rfl,rfl,rfl⟩

end RenewableSelfRevision.HistoricalCore.Panels
