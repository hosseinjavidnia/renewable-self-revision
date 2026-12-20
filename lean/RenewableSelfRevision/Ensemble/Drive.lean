import RenewableSelfRevision.Ensemble.Marked
import RenewableSelfRevision.Hardware.Optimal
import RenewableSelfRevision.Hardware.Patches

open Real Set Matrix Finset
open RenewableSelfRevision RenewableSelfRevision.Supply RenewableSelfRevision.Hardware.Bearing
noncomputable section
namespace RenewableSelfRevision.Ensemble

structure Drive extends Rates where
  hg' : g ≤ 1
  hs' : s ≤ 1
  hh' : h ≤ 1
  hw' : w ≤ 1
  ha' : a ≤ 1
  hk' : k ≤ 1
  hγ' : γ ≤ 1
  hp' : p ≤ 1
  hq' : q < 1
  good : direct g h l < test g s h l p
  ceiling : test g s h l p < 1

namespace Drive
variable (c : Drive)

def v := test c.g c.s c.h c.l c.p

theorem base_pos : 0 < c.base :=
  half_pos (mul_pos c.hg (add_pos (c.hl.trans c.hh) c.hl))

theorem excess : c.base < c.v := c.good

theorem valid_q : c.q ∈ Ioo (0:ℝ) 1 := ⟨c.hq,c.hq'⟩

theorem turn_pos : 0 < c.flip := by
  have p := c.hp
  have hh := c.hl.trans c.hh
  exact half_pos (mul_pos (mul_pos (mul_pos (mul_pos c.hg c.hu.1) c.hs) (by linarith)) hh)

theorem weighted : c.flip < c.u*c.v := by
  have he := mul_pos c.hu.1 (mul_pos (mul_pos c.hg c.hs)
    (mul_pos (show 0 < c.p by linarith [c.hp]) (c.hl.trans c.hh)))
  have ht := mul_nonneg c.hu.1.le (mul_nonneg (mul_pos c.hg c.hs).le
    (mul_nonneg (sub_nonneg.mpr c.hp') c.hl.le))
  unfold Rates.flip v test
  linarith

theorem torque_face {mount r y : Bool} (ha : imprint r y mount = true) (e z : Bool) :
    times (torque mount e z) (times y r) = times z e := by
  have hh := response r y mount e z
  rw [ha] at hh
  generalize times (torque mount e z) (times y r) = b at *
  cases b <;> cases e <;> cases z <;> simp_all [times]

abbrev Command := Bool × Bool × Bool × Bool
abbrev State := Bool × Bool
def face (stock : Bool) (a : Command) :=
  if draw stock a.1 then times a.2.2.2 a.2.2.1 else true

def pulse (stock : Bool) (a : Command) :=
  bern c.u a.1*bern c.q a.2.1*(1/2)*bern c.p a.2.2.2*c.g*
   (if draw stock a.1 then c.s else 1)*stroke c.h c.l (face stock a) a.2.2.1

theorem bern_nn {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (e) : 0 ≤ bern p e := by
  cases e
  · exact sub_nonneg.mpr hp.2
  exact hp.1

def marked : Marked State Command where
  p i a := c.pulse i.1 a
  next i a := (next i.1 a.1 a.2.1,face i.1 a)
  mark i a := if draw i.1 a.1 ∧ a.2.1 ∧ i.2 ≠ a.2.2.1 ∧ face i.1 a = a.2.2.1 then 1 else 0
  nn i a := by
    have hu := bern_nn (Ioo_subset_Icc_self c.hu) a.1
    have hq := bern_nn (Ioo_subset_Icc_self c.valid_q) a.2.1
    have hp := bern_nn (show c.p ∈ Icc (0:ℝ) 1 from ⟨by linarith [c.hp],c.hp'⟩) a.2.2.2
    have hg := c.hg
    have hs := c.hs
    have hh := c.hl.trans c.hh
    have hl := c.hl
    unfold pulse stroke
    split_ifs <;> positivity

def tilt (z : ℝ) : Matrix Bool Bool ℝ :=
  of fun i j => one c.base c.u c.v c.q i j -
    if i && j then (1-z)*c.flip*c.q else 0

theorem tilt_one : c.tilt 1 = one c.base c.u c.v c.q := by
  ext i j
  simp [tilt]

set_option maxHeartbeats 1500000 in
theorem project (z : ℝ) : c.marked.projects Prod.fst z (c.tilt z) := by
  rintro ⟨stock,last⟩ f
  cases stock <;> cases last <;>
    simp [Fintype.sum_prod_type,marked,pulse,face,stroke,bern,draw,next,tilt,Supply.one,
      mulVec,dotProduct,Rates.base,Rates.flip,direct,v,test,times] <;> ring

end Drive
end RenewableSelfRevision.Ensemble
