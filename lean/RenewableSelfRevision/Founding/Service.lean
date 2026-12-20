import RenewableSelfRevision.Founding.Integral
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

/-- At the next opening, a still usable record or an irrevocably
passive unit. The choice on any other successful path remains free.
All such service is counted regardless of successful re-entry. -/
structure Closure (Y : d.Screen) where
  shock : d.Cache → Bool → d.Ω → Outcome.Path n
  after : d.Cache → Bool → d.Ω → Option d.Cache
  latch : ∀ x e w, w ∈ Y.take e → after x e w = some (d.update x e w)

namespace Closure
variable {d} {Y : d.Screen} (c : d.Closure Y)
variable {b u q : ℝ} (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower)

def offered (q : ℝ) (x : d.Cache) (e : Bool)
    (V : Option d.Cache → Bool → ℝ) :=
  d.pay (d.delivered c.shock x e) fun w =>
    q*V (c.after x e w) true + (1-q)*V (c.after x e w) false

def primary (b u q : ℝ) : ℕ → Option d.Cache → Bool → ℝ
  | 0,_,_ => 1
  | m+1,none,_ => b*primary b u q m none false
  | m+1,some x,false =>
    b*(q*primary b u q m (some x) true+(1-q)*primary b u q m (some x) false)
  | m+1,some x,true =>
    (1-u)*b*primary b u q m (some x) true +
    u*((c.offered q x false (primary b u q m)+c.offered q x true (primary b u q m))/2)


include hq in
theorem offered_bounds {D g : ℝ} {V : Option d.Cache → Bool → ℝ}
    (hv : ∀ z y, V z y ∈ Icc 0 D) (hg : ∀ t, g ≤ V (some t) true)
    (x : d.Cache) (e : Bool) :
    c.offered q x e V ∈ Icc 0 (i.upper*D) ∧
    d.μ.real (Y.take e)*(q*g) ≤ c.offered q x e V := by
  let W := fun w => q*V (c.after x e w) true + (1-q)*V (c.after x e w) false
  have hw (w) (_ : w ∈ d.delivered c.shock x e) : W w ∈ Icc 0 D := by
    have hh := hv (c.after x e w) true
    have ht := hv (c.after x e w) false
    have hp := sub_pos.mpr hq.2
    exact ⟨add_nonneg (mul_nonneg hq.1.le hh.1) (mul_nonneg hp.le ht.1),
      (add_le_add (mul_le_mul_of_nonneg_left hh.2 hq.1.le)
        (mul_le_mul_of_nonneg_left ht.2 hp.le)).trans_eq (by ring)⟩
  have ha := d.between hw
  obtain ⟨hs,he⟩ := d.service c.shock x e
  have hD := (hv none false).1.trans (hv none false).2
  refine ⟨⟨by simpa using ha.1,ha.2.trans (mul_le_mul_of_nonneg_right he hD)⟩,
    d.cover_event ((Y.upper e x.1 (c.shock x)).trans hs) ?_ (fun _ h => (hw _ h).1)⟩
  intro w h
  change _ ≤ W w
  unfold W; rw [c.latch x e w h]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hg _) hq.1.le)
    (mul_nonneg (sub_nonneg.mpr hq.2.le) (hv _ _).1)
end Closure

end RenewableSelfRevision.Recovery.Tape.Desk

