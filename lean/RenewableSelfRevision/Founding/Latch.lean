import RenewableSelfRevision.Founding.Law
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open Guard Outcome
variable {d} (Y : d.Screen)
namespace Screen

variable (R : d.Cache → Bool → d.Ω → Path n)

theorem release (x : d.Cache) (e : Bool) (w : d.Ω) (hw : w ∈ Y.take e) :
    let a := outcome i (d.run x.1 (R x) e w)
    a.flip = e ∧ a.released = e ∧ closed a ∧
    (a.released → references d.offset (d.reading e w) ∧ (∀ j, d.receipt e j w)) ∧
    d.update x e w = d.commitData x a.released (d.reading e w) := by
  intro a
  have ht := Y.upper e x.1 (R x) hw
  have hv : a.flip = e := by
    unfold a outcome run actual;split <;>rfl
  have ha : a.released = e := ht.2.2.2.1.2.2.2.1.trans hv
  obtain ⟨_,_,_,_,hr,hc,hk,hf,_,hd⟩ := ht
  refine ⟨hv,ha,⟨hr,hc,hk,hf,hd⟩,?_⟩
  rw [ha]
  cases e
  · exact ⟨fun h => False.elim (Bool.false_ne_true h),rfl⟩
  have h := d.fresh_rank (d.record 1 one_pos x) (R x) (Y.upper true x.1 (R x) hw)
  have he : references d.offset (d.reading true w) := ⟨h.1,h.2.1,h.2.2.1⟩
  refine ⟨fun _ => ⟨he,h.2.2.2⟩,?_⟩
  simp only [commitData,update,if_true,dif_pos he,dif_pos h]
  rfl

theorem journal_hit (D : ℝ) (x : d.Cache) (e : Bool) (w : d.Ω)
    (hw : w ∈ Y.take e) :
    let J := d.journal e R x D
    J.ready w 1 ∧ J.endAt w 1 = d.update x e w ∧
    w ∈ Link.returned J D {d.update x e w} := by
  intro J
  obtain ⟨_,_,hc,he,hj⟩ := Y.release R x e w hw
  have hr : J.ready w 1 := ⟨rfl,hc,fun h => (he h).1⟩
  exact ⟨hr,hj.symm,1,fun k hk h => hk.ne h.1,hr,hc.1,le_rfl,
    (Y.upper e x.1 (R x) hw).2.2,hj.symm⟩

/-- This latch reads the actual release boundary. Changing the event
counted by the analyst has no influence on the physical response. -/
def latchAt (D : ℝ) : d.Closure Y where
  shock := R
  after x e w :=
    let J := d.journal e R x D
    if J.ready w 1 then some (J.endAt w 1) else none
  latch x e w h := by
    obtain ⟨hr,hj,_⟩ := Y.journal_hit R D x e w h
    rw [if_pos hr,hj]

theorem untouched (D : ℝ) (Z : d.Screen) (x : d.Cache) (e : Bool) (w : d.Ω) :
    (Y.latchAt R D).after x e w = (Z.latchAt R D).after x e w := rfl
end Screen

end RenewableSelfRevision.Recovery.Tape.Desk

