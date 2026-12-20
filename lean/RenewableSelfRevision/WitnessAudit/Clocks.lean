import RenewableSelfRevision.WitnessAudit.Ambient
import RenewableSelfRevision.WitnessAudit.Bound
import RenewableSelfRevision.HistoricalFieldAudit.Counts

noncomputable section
namespace RenewableSelfRevision.WitnessAudit
open MeasureTheory Real Predictor Filter
open scoped ENNReal

namespace Ambient
variable {a b μ t p : ℝ}

theorem thinned (hm : 0 ≤ μ) (hp : 0 ≤ p) (hu : p ≤ 1) (k : ℕ) :
    ∑' i, atom μ i * thin p i k = atom (μ*p) k := by
  simp_rw [fun i => split hm hp i k,ENNReal.tsum_mul_left,
    fresh_mass (mul_nonneg hm (sub_nonneg.mpr hu)),mul_one]

def keep (b t : ℝ) := (∫ x in (0:ℝ)..t, exp (-(b*x))) / t

theorem arrivals (a : ℝ) (hb : 0 < b) (ht : 0 < t) :
    0 ≤ keep b t ∧ keep b t ≤ 1 ∧ a*t*keep b t = a/b * (1-exp (-(b*t))) := by
  have he : (∫ x in (0:ℝ)..t, exp (-(b*x))) = (1-exp (-(b*t)))/b := by
    have hh (x : ℝ) : HasDerivAt (fun y => -exp (-(b*y))/b) (exp (-(b*x))) x := by
      convert (((((hasDerivAt_id' x).const_mul b).neg).exp).neg).div_const b using 1
      simp only [Pi.neg_apply]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x)
      (by exact (by fun_prop : Continuous (fun x : ℝ => exp (-(b*x)))).intervalIntegrable _ _)]
    simp
    ring
  have hl := (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hb ht).le))
  have hu := add_one_le_exp (-(b*t))
  unfold keep
  rw [he]
  refine ⟨div_nonneg (div_nonneg (sub_nonneg.mpr hl) hb.le) ht.le,?_,?_⟩
  · rw [div_le_iff₀ ht,div_le_iff₀ hb]
    nlinarith
  · field_simp

theorem equilibrium (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (j : ℕ) :
    (∑' i, atom (a/b) i * transition (a/b) (exp (-(b*t))) i j = atom (a/b) j) ∧
    (∀ i, 0 < transition (a/b) (exp (-(b*t))) i j) := by
  have hp := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb ht))
  exact ⟨invariant (div_pos ha hb).le (exp_pos _).le hp.le j,
    fun i => support (div_pos ha hb) hp i j⟩

def V (n : ℕ) := (n:ℝ)+1

theorem drift (a b : ℝ) (n : ℕ) :
    a*(V (n+1)-V n) + b*n*(V (n-1)-V n) = a-b*n := by
  cases n <;> simp [V]
  ring

theorem negative (a : ℝ) (hb : 0 < b) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → a-b*n ≤ -1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((a+1)/b)
  refine ⟨m,fun n hn => ?_⟩
  have h := (div_lt_iff₀ hb).mp (lt_of_lt_of_le hm (Nat.cast_le.mpr hn))
  linarith
end Ambient

variable {a b r ε t u : ℝ}

theorem quiet {n N : ℕ} (hr : 0 < r) (ht : 0 < t) (he : 0 < ε)
    (hb : 0 < b) (hn : n ≤ N) (hl : r*ε*t ≤ u) (hu : u ≤ r*t) :
    0 < exp (-((r+a+b*N)*t))*(r*ε)^6*t^6/(6:ℕ).factorial ∧
    exp (-((r+a+b*N)*t))*(r*ε)^6*t^6/(6:ℕ).factorial ≤
      poisson u 6 * exp (-((a+b*n)*t)) := by
  constructor
  · positivity
  unfold poisson
  rw [mul_right_comm (exp (-u)),← exp_add]
  have hx : -((r+a+b*N)*t) ≤ -u + -((a+b*n)*t) := by
    have hy : b*n*t ≤ b*N*t := by gcongr
    linarith
  rw [mul_assoc, ← mul_pow, mul_div_assoc]
  have hi := mul_pos (mul_pos hr he) ht
  gcongr

theorem infinitely {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (he : 0 < ε) (hr : 0 < r) (A : Ω → ℝ → ℝ) (ha : ∀ w t, 0 ≤ t → ε*t ≤ A w t)
    (N : Ω → ℝ → ℕ) (hu : ∀ᵐ w ∂μ, Monotone (N w))
    (hm : ∀ n : ℕ, Measurable (fun w => N w ((n:ℝ)^2)))
    (h : ∀ n i : ℕ, μ.real {w | N w ((n:ℝ)^2)=i} = poisson ((n:ℝ)^2) i) :
    ∀ᵐ w ∂μ, Tendsto (fun t => N w (r*A w t)) atTop atTop := by
  filter_upwards [HistoricalFieldAudit.counts N hu hm h] with w hw
  have ht : Tendsto (fun t => r*A w t) atTop atTop :=
    tendsto_atTop_mono' _ (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact mul_le_mul_of_nonneg_left (ha w t ht) hr.le)
      ((tendsto_id.const_mul_atTop he).const_mul_atTop hr)
  have hc : Tendsto (fun t => (N w t:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_gt_atTop (0:ℝ),
      hw.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with t ht' h'
    exact ((lt_div_iff₀ ht').mp h').le
  exact tendsto_natCast_atTop_iff.mp (hc.comp ht)
end RenewableSelfRevision.WitnessAudit
