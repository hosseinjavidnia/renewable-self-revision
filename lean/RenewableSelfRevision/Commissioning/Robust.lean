import RenewableSelfRevision.Commissioning.Transfer
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open scoped Classical

variable {r h : ℚ} {s : Bool} {y : Readings} {I : Axis.Vector}
    {G : ℝ} {J : Bool → Four}

theorem Fit.nonzero (hf : Fit s r h y I J G) (b : Bool) :
    G < |gradient (W s r y I) (J b)| := by
  have hd := hf.direction
  cases b
  · exact hd.scale
  have hh := le_abs_self (sgn s*gradient (W s r y I) (J true))
  rw [abs_mul,unit,one_mul] at hh
  linarith [hd.tilt,hd.scale,hd.bound]

theorem Fit.shifted (hf : Fit s r h y I J G) {b : Bool} {A : ℝ}
    (ha : |A-gradient (W s r y I) (J b)| ≤ G/100) :
    0.99*G < |A| ∧ |(fitted s r h y I b:ℝ)-A| < |A|/10 := by
  let v := gradient (W s r y I) (J b)
  have he := (abs_abs_sub_abs_le_abs_sub A v).trans ha
  have hh : 0.99*G < |A| := by
    have hh : G < |v| := hf.nonzero b
    linarith [(abs_le.mp he).1]
  rw [digital]
  refine ⟨hh,(abs_sub_le _ v _).trans_lt ?_⟩
  have hx : |v-A| ≤ G/100 := by rw [abs_sub_comm];exact ha
  exact (add_le_add (hf.core b) hx).trans_lt (by linarith [hf.direction.bound])

theorem Fit.recomputed (hf : Fit s r h y I J G) {b : Bool} {Q K : Four} {u e d D M : ℝ}
    (ha : ∀ i, 0 ≤ Q i) (hA : 0 < ∑ i, Q i)
    (hu : u ∈ Icc (0:ℝ) 1) (hur : |u-risk s r y| ≤ e)
    (hq : (∑ i, |Q i-shortfall (real I) (real (lower s r y)) i|) ≤ d)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hK : ∀ i, |K i-J b i| ≤ D)
    (hJ : ∀ i, |J b i| ≤ M) (hc : D + M*(e+2*d/(∑ i,Q i)) ≤ G/100) :
    let A := gradient (weights u Q) K
    0.99*G < |A| ∧ |(fitted s r h y I b:ℝ)-A| < |A|/10 := by
  let q := shortfall (real I) (real (lower s r y))
  have hs : 0 < ∑ i,q i := by
    by_contra! h
    have hh : ∑ i,q i = 0 := le_antisymm h (sum_nonneg fun _ _ => shortfall_nonneg _ _ _)
    have hl := hf.nonzero b
    change G < |gradient (weights _ q) (J b)| at hl
    simp [Learning.gradient,weights,hh] at hl
    exact (not_lt_of_ge hf.direction.bound.le) hl
  exact hf.shifted ((recomputed_gradient ha (shortfall_nonneg _ _) hA hs hu.1 hu.2 hur hq
    hD hM hK hJ).trans hc)

theorem conditional_shift {r p A B : ℝ}
    (ha : |A| ≤ 1) (hb : |B| ≤ 1) (hp : 0 ≤ p) (hr : 4*p ≤ r) :
    |Learning.blend p A B-A| ≤ r/2 := by
  rw [show Learning.blend p A B-A = p*(B-A) by unfold Learning.blend;ring,
    abs_mul,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add hb ha)) hp).trans
    (by linarith)

/-- A positive corruption rate, however small, cannot certify a derivative
from bounded marks alone. The weighted mean stays uniformly close but its
slope displacement at zero can be prescribed arbitrarily. -/
theorem derivative_obstruction {p : ℝ} (hp : 0 < p) (d : ℝ) :
    ∃ B : ℝ → ℝ, (∀ x, |B x| ≤ 1) ∧ (∀ x, |Learning.blend p 0 (B x)| ≤ p) ∧
      HasDerivAt (fun x => Learning.blend p 0 (B x)) d 0 := by
  let B := fun x => Real.sin (x*(d/p))
  have hb (x) : |B x| ≤ 1 := Real.abs_sin_le_one _
  refine ⟨B,hb,fun x => ?_,?_⟩
  · simp only [Learning.blend,mul_zero,zero_add,abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (hb x)
  have hd := (((hasDerivAt_id' (0:ℝ)).mul_const (d/p)).sin).const_mul p
  simpa [Learning.blend,B,mul_div_cancel₀ _ hp.ne'] using hd

end RenewableSelfRevision.Commissioning
