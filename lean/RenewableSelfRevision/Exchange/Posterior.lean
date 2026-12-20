import RenewableSelfRevision.Exchange.Gradient

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Commit

def avg (ρ : ℝ) (f : Bool → ℝ) := ρ * f true + (1-ρ) * f false

def risk (ρ R p : ℝ) := avg ρ (fun e => R * chance e p)

def threshold (a b : ℝ) := b/(a+b)

def slope₂ (ρ R d a b : ℝ) := -R*d*(ρ*a-(1-ρ)*b)

def gain (ρ R d a b : ℝ) := -slope₂ ρ R d a b * (R*d*(2*ρ-1))

variable {p R : ℝ → ℝ} {D d x y a b r : ℝ}

theorem mixed_loss (ρ : ℝ) (hp : HasDerivAt p d y) (R : ℝ → ℝ) (x : ℝ)
    (w v₀ v₁ : Rows) :
    HasDerivAt (fun z => avg ρ (fun e => full w (if e then v₀ else v₁) R p e (pair x z)))
      (slope₂ ρ (R x) d (volume w v₀) (volume w v₁)) y := by
  simp only [avg, full, affine_mean, target, first, second, chance,
    if_true, Bool.false_eq_true, if_false]
  have h₀ := (((hp.const_mul (R x)).mul_const (volume w v₀)).const_sub
    (∑ i, w i)).const_mul ρ
  have h₁ := ((((hp.const_sub 1).const_mul (R x)).mul_const (volume w v₁)).const_sub
    (∑ i, w i)).const_mul (1-ρ)
  convert h₀.add h₁ using 1
  unfold slope₂
  ring

theorem mixed_first (ρ : ℝ) (hR : HasDerivAt R D x) (p : ℝ → ℝ) (y : ℝ)
    (w v₀ v₁ : Rows) :
    HasDerivAt (fun z => avg ρ (fun e => full w (if e then v₀ else v₁) R p e (pair z y)))
      (-D*(ρ*p y*volume w v₀ + (1-ρ)*(1-p y)*volume w v₁)) x := by
  simp only [avg,full,affine_mean,target,first,second,chance,
    if_true,Bool.false_eq_true,if_false]
  have h₀ := (((hR.mul_const (p y)).mul_const (volume w v₀)).const_sub
    (∑ i, w i)).const_mul ρ
  have h₁ := (((hR.mul_const (1-p y)).mul_const (volume w v₁)).const_sub
    (∑ i, w i)).const_mul (1-ρ)
  convert h₀.add h₁ using 1
  ring

theorem mixed_survival (ρ R : ℝ) (hp : HasDerivAt p d y) :
    HasDerivAt (fun z => risk ρ R (p z)) (R*d*(2*ρ-1)) y := by
  simp only [risk,avg,chance,if_true,Bool.false_eq_true,if_false]
  convert ((hp.const_mul R).const_mul ρ).add
    (((hp.const_sub 1).const_mul R).const_mul (1-ρ)) using 1
  ring

theorem mixed_finite (ρ R y z : ℝ) :
    risk ρ R z - risk ρ R y = R*(2*ρ-1)*(z-y) := by
  simp [risk,avg,chance]
  ring

theorem gain_formula (ha : 0 < a) (hb : 0 < b) (ρ R d : ℝ) :
    gain ρ R d a b = 2 * (R*d)^2 * (a+b) * ((ρ-threshold a b)*(ρ-1/2)) := by
  unfold gain slope₂ threshold
  field_simp
  ring

theorem gain_test (ha : 0 < a) (hb : 0 < b) (hR : 0 < r) (hd : 0 < d) (ρ : ℝ) :
    (0 < gain ρ r d a b ↔ 0 < (ρ-threshold a b)*(ρ-1/2)) ∧
    (gain ρ r d a b = 0 ↔ ρ = threshold a b ∨ ρ = 1/2) ∧
    (gain ρ r d a b < 0 ↔ (ρ-threshold a b)*(ρ-1/2) < 0) := by
  have hu : 0 < 2*(r*d)^2*(a+b) := by positivity
  rw [gain_formula ha hb,mul_pos_iff_of_pos_left hu]
  simp only [true_and, iff_self, mul_eq_zero, hu.ne', false_or,sub_eq_zero]
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hu (b := (ρ-threshold a b)*(ρ-1/2)) (c:=0))

theorem thresholds (ha : 0 < a) (hb : a < b) :
    threshold a b ∈ Ioo (1/2:ℝ) 1 := by
  have hu : 0 < a+b := by linarith
  exact ⟨(lt_div_iff₀ hu).mpr (by linarith),(div_lt_one hu).mpr (by linarith)⟩

theorem conflict (ha : 0 < a) (hb : a < b) (hr : 0 < r) (hd : 0 < d) :
    gain 0 r d a b > 0 ∧ gain 1 r d a b > 0 ∧
    ∃ ρ ∈ Ioo (1/2:ℝ) (threshold a b), gain ρ r d a b < 0 := by
  obtain ⟨hl,hu⟩ := thresholds ha hb
  obtain ⟨z,hz,hz'⟩ := exists_between hl
  have h := gain_test ha (ha.trans hb) hr hd
  refine ⟨(h 0).1.mpr ?_,(h 1).1.mpr ?_,z,⟨hz,hz'⟩,(h z).2.2.mpr ?_⟩
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

theorem physical_conflict {B r C W : ℕ} (hr : B < r) (hc : C ≤ B) (hw : 4*r+B ≤ W)
    {w : Rows} (ha : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R) (hd : 0 < d) :
    let a := volume w (margins W (residual r B C true))
    let b := volume w (margins W (residual r B C false))
    ∃ ρ ∈ Ioo (1/2:ℝ) (threshold a b), gain ρ R d a b < 0 := by
  intro a b
  have hw' := (storage hr hc hw true).2.2.2.2.2.1
  have h1 : 0 < a := (volume_mem ha (show residual r B C true ≤ W by omega)).1
  have h2 : a < b := sub_pos.mp (by
    unfold a b
    rw [volume_gap hc]
    have := ha 0
    have : 0 < r := by omega
    positivity)
  exact (conflict h1 h2 hR hd).2.2

end RenewableSelfRevision.Exchange



