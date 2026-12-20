import RenewableSelfRevision.Predictor.Poisson

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

theorem forward (Q : Matrix S S ℝ) (t : ℝ) : HasDerivAt (flow Q) (flow Q t * Q) t :=
  hasDerivAt_exp_smul_const Q t

theorem backward (Q : Matrix S S ℝ) (t : ℝ) : HasDerivAt (flow Q) (Q * flow Q t) t :=
  hasDerivAt_exp_smul_const' Q t

theorem continuous_flow (t : ℝ) : Continuous (fun Q : Matrix S S ℝ => flow Q t) :=
  (NormedSpace.exp_continuous (𝕂:=ℝ)).comp ((continuous_const (y:=t)).smul continuous_id)

theorem powers (hp : Subkernel P) (hr : Subkernel R) (n : ℕ) :
    ‖P^n-R^n‖ ≤ n * ‖P-R‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,
      show P^n*P-R^n*R = (P^n-R^n)*P + R^n*(P-R) by rw [sub_mul,mul_sub];abel]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hp.norm).trans ih)
    · exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (hr.pow n).norm)

theorem perturb (h : Killed Q) (h' : Killed R) (ht : 0 ≤ t) :
    ‖flow Q t - flow R t‖ ≤ t * ‖Q-R‖ := by
  let c := ‖Q‖ + ‖R‖ + 1
  have hc : 0 < c := by unfold c;positivity
  have hq := h.uniform hc (fun i => (diagonal_le Q i).trans
    (by unfold c;linarith [norm_nonneg R]))
  have hr := h'.uniform hc (fun i => (diagonal_le R i).trans
    (by unfold c;linarith [norm_nonneg Q]))
  have he := (uniformization Q hc t).sub (uniformization R hc t)
  have he' : (c*t)*‖Step Q c - Step R c‖ = t*‖Q-R‖ := by
    rw [Step,Step,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc)]
    field_simp
  rw [←he']
  refine he.norm_le_of_bounded ((poisson_mean (c*t)).mul_right _) ?_
  intro n
  have hp := poisson_nn (mul_nonneg hc.le ht) n
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (powers hq hr n) hp

structure Law (ν : S → ℝ) : Prop where
  nn : ∀ i, 0 ≤ ν i
  sum : ∑ i, ν i = 1

variable {ν η f : S → ℝ}

def tv (ν η : S → ℝ) := (∑ i, |ν i-η i|)/2

def payoff (ν : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :=
  ∑ i, ν i * (P *ᵥ f) i

theorem Subkernel.maps (hp : Subkernel P) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (i : S) :
    (P *ᵥ f) i ∈ Icc (0:ℝ) 1 := by
  rw [Matrix.mulVec,dotProduct]
  exact ⟨sum_nonneg (fun _ _ => mul_nonneg (hp.nn _ _) (hf _).1),
    (sum_le_sum (fun j _ => mul_le_of_le_one_right (hp.nn i j) (hf j).2)).trans (hp.rows i)⟩

theorem payoff_range (hn : Law ν) (hp : Subkernel P) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    payoff ν P f ∈ Icc (0:ℝ) 1 := by
  exact ⟨sum_nonneg (fun _ _ => mul_nonneg (hn.nn _) (hp.maps hf _).1),
    (sum_le_sum (fun i _ => mul_le_of_le_one_right (hn.nn i)
      (hp.maps hf i).2)).trans hn.sum.le⟩

theorem payoff_tv (hn : Law ν) (he : Law η) (hp : Subkernel P) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    |payoff ν P f - payoff η P f| ≤ tv ν η := by
  have eq : payoff ν P f - payoff η P f =
      ∑ i, (ν i-η i)*((P *ᵥ f) i-1/2) := by
    simp only [payoff,sub_mul,mul_sub,sum_sub_distrib,←sum_mul,hn.sum,he.sum]
    ring
  rw [eq,tv,sum_div]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
    obtain ⟨hl,hu⟩ := hp.maps hf i
    constructor <;> linarith)) (abs_nonneg _)

theorem payoff_norm (hn : Law ν) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    |payoff ν P f - payoff ν R f| ≤ ‖P-R‖ := by
  rw [payoff,payoff,←sum_sub_distrib]
  have hu : ‖f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (hf i).1];exact (hf i).2)
  have hp := (Matrix.linfty_opNorm_mulVec (P-R) f).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun i => ν i*‖P-R‖)
    (fun i _ => ?_)).trans_eq (by rw [←sum_mul,hn.sum,one_mul]))
  rw [←mul_sub,abs_mul,abs_of_nonneg (hn.nn i)]
  have he := (norm_le_pi_norm ((P-R)*ᵥf) i).trans hp
  rw [Matrix.sub_mulVec,Pi.sub_apply,Real.norm_eq_abs] at he
  exact mul_le_mul_of_nonneg_left he (hn.nn _)

theorem drift (hn : Law ν) (he : Law η) (h : Killed Q) (h' : Killed R) (ht : 0 ≤ t)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    |payoff ν (flow Q t) f - payoff η (flow R t) f| ≤ min 1 (tv ν η + t*‖Q-R‖) := by
  refine le_min ?_ ?_
  · obtain ⟨hl,hu⟩ := payoff_range hn (h.subkernel ht) hf
    obtain ⟨hl',hu'⟩ := payoff_range he (h'.subkernel ht) hf
    rw [abs_le]
    constructor <;> linarith
  exact (abs_sub_le _ (payoff η (flow Q t) f) _).trans
    (add_le_add (payoff_tv hn he (h.subkernel ht) hf)
      ((payoff_norm he hf).trans (perturb h h' ht)))

end RenewableSelfRevision.Predictor

