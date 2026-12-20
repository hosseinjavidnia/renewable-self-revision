import RenewableSelfRevision.Formation.Transfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Formation

/-- Intensity scaled by site-specific adhesion. -/
def occupied (a x : ℝ) := 1 - exp (-(a*x))

theorem adhesion {a l h x X : ℝ} (hl : 0 < l) (ha : a ∈ Icc l h)
    (hx : x ∈ Icc (0:ℝ) X) :
    l*exp (-(h*X))*x ≤ occupied a x ∧ occupied a x ≤ h*x ∧
    exp (-(h*X)) ≤ 1 - occupied a x := by
  have ha0 := hl.le.trans ha.1
  have hn := mul_le_mul ha.2 hx.2 hx.1 (ha0.trans ha.2)
  have he := exp_le_exp.mpr (neg_le_neg hn)
  have hp := mul_le_mul_of_nonneg_right (add_one_le_exp (a*x)) (exp_pos (-(a*x))).le
  rw [add_mul, ← exp_add, add_neg_cancel, exp_zero] at hp
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right ha.1 hx.1)
    he (exp_pos _).le (mul_nonneg ha0 hx.1)
  unfold occupied
  exact ⟨by linarith, by linarith [add_one_le_exp (-(a*x)),
    mul_le_mul_of_nonneg_right ha.2 hx.1], by linarith⟩

def contacts (n : ℕ) (a : Fin n → ℝ) (x : ℝ) := ∏ j, occupied (a j) x

theorem contact_bounds {n : ℕ} {a : Fin n → ℝ} {l h x X : ℝ}
    (hl : 0 < l) (ha : ∀ i, a i ∈ Icc l h) (hx : x ∈ Icc (0:ℝ) X) :
    (l*exp (-(h*X)))^n * x^n ≤ contacts n a x ∧ contacts n a x ≤ h^n * x^n := by
  have hx0 := hx.1
  have hp : ∀ i, 0 ≤ occupied (a i) x :=
    fun i => le_trans (by positivity) (adhesion hl (ha i) hx).1
  have hc : ∀ t : ℝ, t^n = ∏ _ : Fin n, t := by simp
  unfold contacts
  constructor
  · rw [← mul_pow, hc]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => (adhesion hl (ha i) hx).1)
  · rw [← mul_pow, hc]
    exact Finset.prod_le_prod (fun i _ => hp i) (fun i _ => (adhesion hl (ha i) hx).2.1)

/-- Include the side recess separately from the internal trench positions.
All other growth, bond and holding requirements are in g. -/
theorem geometry {d : ℕ} (a : Fin 2 → ℝ) (b : Fin d → ℝ) {l h x y X Y g : ℝ}
    (hl : 0 < l) (ha : ∀ i, a i ∈ Icc l h) (hb : ∀ i, b i ∈ Icc l h)
    (hx : x ∈ Icc (0:ℝ) X) (hy : y ∈ Icc (0:ℝ) Y) (hg : 0 < g) :
    let c := g * (l*exp (-(h*X)))^2 * (l*exp (-(h*Y)))^d
    0 < c ∧ c*x^2*y^d ≤ g * contacts 2 a x * contacts d b y := by
  have h1 := (contact_bounds hl ha hx).1
  have h2 := (contact_bounds hl hb hy).1
  have hy0 := hy.1
  dsimp only
  constructor
  · positivity
  calc
    _ = g * ((l*exp (-(h*X)))^2*x^2) * ((l*exp (-(h*Y)))^d*y^d) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1 hg.le) h2 (by positivity)
      (mul_nonneg hg.le (le_trans (by positivity) h1))

/-- First layer followed by the remaining sites. The latter bound applies
to a first error given a correct parent and includes a missed deadline. -/
theorem hardware {p layer copied mismatch timeout : ℝ} {D n N : ℕ}
    (hp : p ∈ Icc (0:ℝ) 1) (hn : n ≤ D)
    (hfirst : p^n ≤ layer)
    (hcopy : (1 - (N:ℝ)*(mismatch+timeout))*layer ≤ copied)
    (hbudget : (N:ℝ)*(mismatch+timeout) ≤ 1/2) :
    p^D/2 ≤ copied := by
  have hl := (pow_le_pow_of_le_one hp.1 hp.2 hn).trans hfirst
  have h0 := le_trans (pow_nonneg hp.1 D) hl
  linarith [mul_le_mul_of_nonneg_right hbudget h0]

/-- At fixed size the total first-error budget can always be met with
finite binding discrimination and finite positive timeout. -/
theorem copy_budget (N : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ∃ B T : ℝ, 0 < B ∧ 0 < T ∧ (N:ℝ)*((a-1)*exp (-B)+exp (-T)) ≤ 1/2 := by
  let z := 2*((N:ℝ)+1)*a
  have hz : 1 < z := by unfold z; nlinarith
  refine ⟨log z, log z, log_pos hz, log_pos hz, ?_⟩
  have hz0 : 0 < z := by linarith
  rw [exp_neg, exp_log hz0]
  have hi : (N:ℝ)*((a-1)*z⁻¹ + z⁻¹) = (N:ℝ)*a/z := by rw [div_eq_mul_inv]; ring
  rw [hi, div_le_iff₀ hz0]
  unfold z
  linarith

end RenewableSelfRevision.Formation



namespace RenewableSelfRevision.Formation

/-- Linear union bound on failure of successive attachments. Earlier
failure can spoil all descendants, so the step test is only on intact
prefixes. -/
theorem first_error (p : ℕ → ℝ) {ε : ℝ} (n : ℕ)
    (he : 0 ≤ ε) (hstop : ∀ j < n, p j ≤ p 0)
    (hattach : ∀ j < n, (1-ε)*p j ≤ p (j+1)) :
    (1-(n:ℝ)*ε)*p 0 ≤ p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun j hj => hstop j (by omega)) (fun j hj => hattach j (by omega))
    rw [Nat.cast_succ]
    linarith [hattach n (by omega),
      mul_le_mul_of_nonneg_left (hstop n (by omega)) he]

theorem layer (p : ℕ → ℝ) {p₀ : ℝ} (n : ℕ)
    (he : 0 ≤ p₀) (h0 : p 0 = 1)
    (hstep : ∀ j < n, p₀*p j ≤ p (j+1)) :
    p₀^n ≤ p n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (fun j hj => hstep j (by omega))) he).trans
      (hstep n (by omega))

/-- For finite disjoint layouts, the least required occupancy count
controls the dilution exponent. Each layout can have its own constants. -/
theorem minimum_layout {I : Type*} [Fintype I] (r : I → ℕ)
    (c C p : I → ℝ) (i : I) (hmin : ∀ j, r i ≤ r j)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hc : 0 < c i) (hC : ∀ j, 0 ≤ C j) (hn : ∀ j, 0 ≤ p j)
    (hl : c i * z^(r i) ≤ p i) (hu : ∀ j, p j ≤ C j * z^(r j)) :
    0 < c i ∧ c i * z^(r i) ≤ ∑ j, p j ∧
       ∑ j, p j ≤ (∑ j, C j) * z^(r i) := by
  refine ⟨hc, hl.trans (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ _)), ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (hu j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hz.1 hz.2 (hmin j)) (hC j))

end RenewableSelfRevision.Formation
