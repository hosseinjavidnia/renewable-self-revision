import RenewableSelfRevision.Markov.Quadratic
import RenewableSelfRevision.Markov.Covariance

/-! A one-step characteristic kernel. A state-dependent second-order
term removes the conditional variance fluctuations. This avoids
assuming that the edge labels or their conditional variances are iid. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Filter Topology
open Complex (I)
variable {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (o : S)
    (X : S → A → ℝ)

def variance (i : S) := ∑ a, Q.p i a * (X i a)^2
def sigmaSq := Q.mean o (Q.variance X)
def D (i : S) : ℝ := -(Q.solve o (Q.variance X) i) / 2
def shift (t : ℝ) (i : S) : ℂ := 1 + (t:ℂ)^2 * Q.D o X i
def phase (t x : ℝ) := Complex.exp ((t:ℂ) * (x * I))
def decay (t v : ℝ) := Complex.exp ((t:ℂ)^2 * (-(v:ℂ)/2))

def twist (t : ℝ) (f : S → ℂ) (i : S) :=
  ∑ a, (Q.p i a:ℂ) * (phase t (X i a) * f (Q.dest i a))

omit [Fintype S] [Fintype A] in
theorem phase_unit (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase,← mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

omit [Fintype S] [Fintype A] in
theorem decay_eq (t v : ℝ) : decay t v = (Real.exp (t^2 * (-v/2)):ℂ) := by
  simp [decay]

omit [Fintype S] [Fintype A] in
theorem decay_le {v : ℝ} (h : 0 ≤ v) (t : ℝ) : ‖decay t v‖ ≤ 1 := by
  rw [decay_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)

omit [Fintype S] in
theorem variance_pos (i : S) : 0 ≤ Q.variance X i :=
  sum_nonneg fun a _ => mul_nonneg (Q.nn _ a) (sq_nonneg _)

theorem sigmaSq_pos : 0 ≤ Q.sigmaSq o X := by
  rw [sigmaSq,mean_weight]
  exact sum_nonneg fun i _ => mul_nonneg (Q.weight_pos o i).le (Q.variance_pos X i)

theorem variance_anchor (i : S) :
    (∑ a, Q.p i a * (-(X i a)^2/2 + Q.D o X (Q.dest i a))) =
      -(Q.sigmaSq o X)/2 + Q.D o X i := by
  have h := Q.poisson o (Q.variance X) i
  have e (a) : Q.p i a * (-(X i a)^2/2 + Q.D o X (Q.dest i a)) =
      -(Q.p i a*(X i a)^2)/2 -
      (Q.p i a * Q.solve o (Q.variance X) (Q.dest i a))/2 := by unfold D; ring
  simp_rw [e,sum_sub_distrib,← sum_div,sum_neg_distrib]
  unfold sigmaSq D
  unfold avg at h
  change -Q.variance X i / 2 - _ = _
  linarith

omit [Fintype S] [Fintype A] in
theorem phase_quadratic (x d : ℝ) :
    Quadratic (fun t => phase t x * (1+(t:ℂ)^2*d)) 1 (x*I) (-((x:ℂ)^2)/2 + d) := by
  have h : Tendsto (fun t : ℝ => Complex.exp (t * (x * I))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (small_t.mul_const (x*I)).cexp
  simpa only [phase,mul_pow,Complex.I_sq,mul_neg_one,one_mul] using
    (exp_linear (x*I)).mul_shift h d

theorem twist_quadratic (zero : ∀ i, ∑ a, Q.p i a * X i a = 0) (i : S) :
    Quadratic (fun t => Q.twist X t (Q.shift o X t) i) 1 0
      (-(Q.sigmaSq o X:ℂ)/2 + Q.D o X i) := by
  have h := Quadratic.sum univ (fun a _ =>
    (phase_quadratic (X i a) (Q.D o X (Q.dest i a))).const_mul (Q.p i a))
  have p : ∑ a, (Q.p i a:ℂ) * 1 = 1 := by
    simp [← Complex.ofReal_sum,Q.total]
  have z : ∑ a, (Q.p i a:ℂ) * (X i a * I) = 0 := by
    simp_rw [← mul_assoc,← sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,zero]
    simp
  have d : (∑ a, (Q.p i a:ℂ) * (-((X i a:ℂ)^2)/2 + Q.D o X (Q.dest i a))) =
      -(Q.sigmaSq o X:ℂ)/2 + Q.D o X i := by exact_mod_cast Q.variance_anchor o X i
  rw [p,z,d] at h
  exact h

theorem defect_zero (zero : ∀ i, ∑ a, Q.p i a * X i a = 0) (i : S) :
    Tendsto (fun t : ℝ => (Q.twist X t (Q.shift o X t) i -
      decay t (Q.sigmaSq o X) * Q.shift o X t i)/(t:ℂ)^2) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun t => decay t (Q.sigmaSq o X)) (𝓝[>] 0) (𝓝 1) := by
    simpa [decay] using ((small_t.pow 2).mul_const (-(Q.sigmaSq o X:ℂ)/2)).cexp
  have hs := (exp_quadratic (-(Q.sigmaSq o X:ℂ)/2)).mul_shift hh (Q.D o X i)
  have ht := Q.twist_quadratic o X zero i
  rw [one_mul] at hs
  unfold Quadratic at hs ht
  have hd := ht.sub hs
  rw [sub_self] at hd
  refine hd.congr fun t => ?_
  unfold decay shift
  ring

end RenewableSelfRevision.Markov.Law
