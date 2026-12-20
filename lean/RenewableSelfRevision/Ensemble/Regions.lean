import RenewableSelfRevision.Ensemble.Installation
import RenewableSelfRevision.Hardware.Capital

open Real Set MeasureTheory Finset
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Bearing
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ}

theorem confidence (N : Marks (Fin n) μ) {δ p : ℝ} (hd : 0 < δ) (hp : 0 < p)
    (h : ∀ i, p ≤ μ.real (N.hit i)) (hn : log (1/δ)/p ≤ n) :
    1-δ ≤ μ.real (⋃ i, N.hit i) := by
  have he := (appearance (x:=1) (j:=1) (L:=p) (U:=1) N
    (by simpa using fun i => And.intro (h i) measureReal_le_one)).1
  apply le_trans _ he
  apply sub_le_sub_left
  rw [one_pow,mul_one,←Real.log_le_log_iff (exp_pos _) hd,Real.log_exp]
  rw [Real.log_div one_ne_zero hd.ne',Real.log_one] at hn
  linarith [(div_le_iff₀ hp).mp hn]

theorem copy_price (p q : ℕ → ℝ) {r ε : ℝ} {D N d n : ℕ}
    (hr : r ∈ Ioc (0:ℝ) 1) (he : 0 ≤ ε) (hd : d ≤ D) (hn : n ≤ N)
    (h0 : p 0 = 1) (h1 : ∀ i < d, r*p i ≤ p (i+1)) (hcut : p d = q 0)
    (hs : ∀ i < n, q i ≤ q 0) (h2 : ∀ i < n, (1-ε)*q i ≤ q (i+1)) (hq : 0 ≤ q n)
    (budget : (N:ℝ)*ε ≤ 1/2) : 0 < r^D/2 ∧ r^D/2 ≤ q n := by
  have hr' := hr.1
  refine ⟨by positivity,le_trans ?_ (layout p q ⟨hr.1.le,hr.2⟩ he hd hn h0 h1 hcut hs h2 hq)⟩
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_max_of_le_right (by linarith)) (by positivity)

/-- Shared drives may be continuous. The premise for each region
is only conditional independence of local experiments given that drive.
Q is the average subsequent success probability across the regions. -/
theorem conditional_regions {h s : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (success late : Fin n → Ω → ℝ)
    (Q H : Ω → ℝ) (hq : Measurable Q) (hi : Integrable Q μ) (hj : Integrable H μ)
    (hu : ∀ ω, Q ω ≤ 1) (hp : ∀ ω, 0 ≤ H ω)
    (he : h ≤ ∫ ω, Q ω ∂μ) (hq' : ∀ ω, (n:ℝ)*Q ω = ∑ i, late i ω)
    (hf : ∀ ω, H ω = 1-∏ i, (1-success i ω))
    (h₁ : ∀ i ω, success i ω ≤ 1) (h₂ : ∀ i ω, s*late i ω ≤ success i ω) :
    h/2 ≤ μ.real {ω | h/2 ≤ Q ω} ∧
      h/2*(1-exp (-((n:ℝ)*s*h/2))) ≤ ∫ ω, H ω ∂μ := by
  refine common_drive μ Q H hq hi hj hu hp hh (by positivity) he ?_
  intro ω
  rw [hf,mul_comm (n:ℝ),mul_assoc,hq',mul_sum]
  exact conditional_product _ _ (fun i => h₁ i ω) (fun i => h₂ i ω)

theorem charge {n L d C w s p t loss P material storage : ℝ}
    (hn : 0 ≤ n) (hl : 1 ≤ L) (hd : 0 ≤ d) (hc : 0 ≤ C) (ht : 0 ≤ t) (hP : 1 ≤ P)
    (hc' : d ≤ C*(1+log L)) (hw' : w ≤ C*L*(1+log L))
    (hs' : s ≤ C*L*(1+d)) (hp' : p ≤ C*L*(1+d)) (ht' : t ≤ C*L) (hloss' : loss ≤ C/L)
    (hmat : material ≤ C*Lane.volume L) (hstorage : storage ≤ C*Lane.volume L) :
    n*P*(w+p*t+material) ≤ (2*C+C^2*(1+C))*n*P*L^2*(1+log L) ∧
    n*(s+storage) ≤ (C*(1+C)+C)*n*L^2*(1+log L) ∧
    P*t ≤ C*P*(L+2) ∧ exp (-(C*C)) ≤ exp (-(loss*t)) := by
  obtain ⟨ha,hb,hc'⟩ := parallel_budget hn hl hd hc ht hc' hw' hs' hp' ht' hloss'
  unfold Lane.volume at *
  have hP' : 0 ≤ P := by linarith
  refine ⟨?_,?_,?_,hc'⟩
  · linarith [mul_le_mul_of_nonneg_left hb hP',
      mul_le_mul_of_nonneg_left hmat (mul_nonneg hn hP')]
  · have hg := log_nonneg hl
    have hl' : 0 ≤ L := by linarith
    linarith [mul_le_mul_of_nonneg_left hstorage hn,
      mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith)
        (show 0 ≤ C*(1+C)*n*(1+log L) by positivity)]
  linarith [mul_le_mul_of_nonneg_left ht' hP',mul_nonneg hP' hc]

end RenewableSelfRevision.Ensemble
