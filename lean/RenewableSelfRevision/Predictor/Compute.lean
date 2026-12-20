import RenewableSelfRevision.Predictor.Precision
import RenewableSelfRevision.Predictor.Flow

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

variable {u : ℝ} {m n : ℕ}

def evaluate {F : Type*} [Field F] (P : Matrix S S F) (u : F) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (u^i/i.factorial) • P^i

def approx {F : Type*} [Field F] (Q : Matrix S S F) (a t : F) (m n : ℕ) :=
  (1-a*t/m)^m • evaluate (1+a⁻¹ • Q) (a*t) n

def allowance {F : Type*} [Field F] (u : F) (m n : ℕ) :=
  (u^n / n.factorial)*(1-u/(n+1))⁻¹ + (((1+u/m)^m)⁻¹-(1-u/m)^m)*((1-u/m)^m)⁻¹

theorem allowance_cast (u : ℚ) (m n : ℕ) :
    (allowance u m n : ℝ) = allowance (u:ℝ) m n := by simp [allowance]

theorem matrix_smul_cast (x : ℚ) (Q : Matrix S S ℚ) :
    (Rat.castHom ℝ).mapMatrix (x • Q) = (x:ℝ) • (Rat.castHom ℝ).mapMatrix Q := by
  ext i j
  simp [RingHom.mapMatrix_apply]

theorem approx_cast (Q : Matrix S S ℚ) (a t : ℚ) (m n : ℕ) :
    (Rat.castHom ℝ).mapMatrix (approx Q a t m n) =
      approx ((Rat.castHom ℝ).mapMatrix Q) (a:ℝ) (t:ℝ) m n := by
  simp only [approx,evaluate,matrix_smul_cast,map_sum,map_pow,map_add,map_one]
  push_cast
  rfl

theorem allowance_limit (u : ℝ) :
    Tendsto (fun n => allowance u n n) atTop (𝓝 0) := by
  have hc : Tendsto (fun m : ℕ => (1-u/m)^m) atTop (𝓝 (exp (-u))) := by
    simpa only [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-u)
  simpa only [zero_mul,add_zero] using
    (ratio_limit u).add ((corner_limit u).mul (hc.inv₀ (exp_pos _).ne'))

theorem evaluate_norm (hp : Subkernel P) (hu : 0 ≤ u) (n : ℕ) :
    ‖evaluate P u n‖ ≤ exp u := by
  have hs := NormedSpace.expSeries_div_hasSum_exp ℝ u
  rw [←Real.exp_eq_exp_ℝ] at hs
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum ?_)
    ((hs.summable.sum_le_tsum (Finset.range n) (fun i _ => by positivity)).trans_eq hs.tsum_eq))
  intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hp.pow _).norm

theorem exp_evaluate (Q : Matrix S S ℝ) (a t : ℝ) (n : ℕ) :
    truncated Q a t n = exp (-(a*t)) • evaluate (Step Q a) (a*t) n := by
  simp only [truncated,evaluate,poisson,smul_sum,smul_smul]

theorem exp_upper (hu : 0 ≤ u) (hm : u < m) :
    exp u ≤ ((1-u/m)^m)⁻¹ := by
  rw [←neg_neg u,exp_neg]
  simp only [neg_neg]
  have h : 0 < (1-u/m)^m := pow_pos
    (sub_pos.mpr ((div_lt_one (hu.trans_lt hm)).mpr hm)) _
  exact (inv_le_inv₀ (exp_pos _) h).mpr (exp_negative hu hm).1

theorem approx_error (h : Killed Q) (ha : 0 < a) (hb : ∀ i, -Q i i ≤ a) (ht : 0 ≤ t)
    (hm : a*t < m) (hn : a*t < (n:ℝ)+1) :
    ‖flow Q t - approx Q a t m n‖ ≤ allowance (a*t) m n := by
  have hu := mul_nonneg ha.le ht
  have he := exp_negative hu hm
  refine (norm_sub_le_norm_sub_add_norm_sub _ (truncated Q a t n) _).trans
    (add_le_add ((truncation h ha hb ht n).trans (ratio_tail hu hn)) ?_)
  rw [exp_evaluate,approx,Step,←sub_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr he.1)]
  exact mul_le_mul (sub_le_sub he.2 le_rfl)
    ((evaluate_norm (h.uniform ha hb) hu n).trans (exp_upper hu hm))
    (norm_nonneg _) (sub_nonneg.mpr (he.1.trans he.2))



theorem grid_enclosure {ν η : S → ℝ} (hv : Law ν) (he : Law η) (hq : Killed Q)
    (hr : Killed R) (ha : 0 < a) (hb : ∀ i, -R i i ≤ a) (ht : 0 ≤ t)
    (hm : a*t < m) (hn : a*t < (n:ℝ)+1) :
    |alive ν (flow Q t)-alive η (approx R a t m n)| ≤
      tv ν η + t*‖Q-R‖ + allowance (a*t) m n := by
  rw [alive_eq,alive_eq]
  have hf : ∀ i : S, (1 : S → ℝ) i ∈ Icc (0:ℝ) 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  exact (abs_sub_le _ (payoff η (flow R t) 1) _).trans
    (add_le_add ((drift hv he hq hr ht hf).trans (min_le_right ..))
      ((payoff_norm he hf).trans (approx_error hr ha hb ht hm hn)))

end RenewableSelfRevision.Predictor
