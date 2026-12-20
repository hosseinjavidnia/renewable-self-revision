import RenewableSelfRevision.Founding.Deployment
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open RenewableSelfRevision.Latches RenewableSelfRevision.JointLearning RenewableSelfRevision.Commit
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ}

structure Direction (s a b G : ℝ) : Prop where
  sign : |s| = 1
  bound : 0 < G
  scale : G < |a|
  tilt : |a| < 0.03*(s*b)

theorem Direction.estimate {s a b G x y : ℝ} (h : Direction s a b G)
    (hx : |x-a| ≤ G/10) (hy : |y-b| ≤ G/10) :
    0 < s*y ∧ |x/y| ∈ Ioo (0:ℝ) (1/10) :=
  outward h.sign (h.bound.trans h.scale) h.tilt
    (hx.trans (by linarith [h.scale])) (hy.trans (by linarith [h.scale]))

theorem catalytic_direction {η v : ℝ} {M H : ℕ} (c : Design.Calendar H M η ε τ v)
    (hv : 0 < v) {B : Tank} {d p g u s : ℝ} {L : Four}
    (ha : Forecast.Allowed B d p) (hg : g ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc v 1) (hs : |s| = 1)
    (hl : let t := (1:ℝ)/(c.v:ℝ)^2
          ∀ i, mixedBase B 50 4 1 d g t 1 p i-L i ∈ Icc 0 (t^2)) :
    let t := (1:ℝ)/(c.v:ℝ)^2
    let r := Forecast.plane B d p g t u L
    Direction s (r 1 0) (r 0 s) (0.0001*t*v) := by
  intro t r
  have ht : 0 < t := c.window.1
  obtain ⟨_,hx,_,hk⟩ := c.window.2 B d p g u s L ha hg hu hs hl
  have h : 0 < 0.0001*t*v := by positivity
  have hr : 0 < r 1 0 := h.trans hx
  exact ⟨hs,h,by rw [abs_of_pos hr];exact hx,by rw [abs_of_pos hr];exact hk⟩

theorem exchange_direction {p u a b r m z s : ℝ}
    (hp : p ∈ Icc (0.995:ℝ) 1) (hu : 0 < u)
    (ha : a ∈ Icc u (2*u)) (hb : b ∈ Icc u (2*u))
    (hr : r ∈ Ioc (0.998:ℝ) 1) (hm : 0 < m)
    (hz : z ∈ Icc m 0.0012) (hs : |s| = 1) :
    let x := -(r*z*(0.05*p*a + 0.95*(1-p)*b))
    let y := r*(0.95*0.05*log 19)*(p*a - (1-p)*b)
    Direction s x (s*y) (0.049*m*u) := by
  intro x y
  obtain ⟨h,_,_,hl,hk⟩ := at_detent hp hu ha hb hr hm hz
  have hh : s*(s*y) = y := by rw [←mul_assoc,←sq,←sq_abs,hs,one_pow,one_mul]
  have hx : x < 0 := hl
  exact ⟨hs,by positivity,by rw [abs_of_neg hx];exact h,by rw [hh];exact hk⟩

end RenewableSelfRevision.Recovery.Tape
