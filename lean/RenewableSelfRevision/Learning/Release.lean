import RenewableSelfRevision.Learning.Attainment
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}

def mixture (T : Trials μ F) (ν : Measure ℝ) (n : ℕ) (ω : Ω) :=
  ∫ z, capital T z n ω ∂ν

theorem capital_uniform (T : Trials μ F) (n : ℕ) (ω : Ω) (z : ℝ) :
    |capital T z n ω| ≤ exp (2*n) := by
  have hn : retained T n ω ≤ n := by
    have hh := Finset.sum_le_sum (s := Finset.range n) (f := fun i => T.keep i ω)
      (g := fun _ => (1:ℝ)) fun i _ => by rcases T.keep_cases i ω with h | h <;> simp [h]
    simpa [retained] using hh
  have hh : z * centeredScore T n ω ≤ |z| * (retained T n ω * 2) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (centered_bound T n ω) (abs_nonneg _)
  have he := mul_nonneg (retained_nonneg T n ω) (sq_nonneg (|z|-2))
  rw [sub_sq, sq_abs] at he
  rw [capital, abs_exp, exp_le_exp]
  linarith

theorem jointly_measurable (T : Trials μ F) (n : ℕ) {G : MeasurableSpace Ω}
    (h : F n ≤ G) :
    @Measurable (Ω × ℝ) ℝ (@MeasurableSpace.prod Ω ℝ G inferInstance) inferInstance
      (Function.uncurry (fun ω z => capital T z n ω)) := by
  have hx := (centered_measurable T n).mono h le_rfl
  have hy := (retained_measurable T n).mono h le_rfl
  exact ((measurable_snd.mul (hx.comp measurable_fst)).sub
    (((hy.comp measurable_fst).mul (measurable_snd.pow_const 2)).div_const 2)).exp

variable [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem jointly_integrable (T : Trials μ F) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (A : Set Ω) : Integrable (Function.uncurry (fun ω z => capital T z n ω))
      ((μ.restrict A).prod ν) := by
  refine Integrable.of_bound (jointly_measurable T n (F.le n)).aestronglyMeasurable
    (exp (2*n)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact capital_uniform T n x.1 x.2

theorem mixture_supermartingale (T : Trials μ F) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Supermartingale (mixture T ν) F μ := by
  apply supermartingale_of_setIntegral_succ_le
  · intro n
    exact @StronglyMeasurable.integral_prod_right Ω ℝ ℝ (F n) _ ν _ _ _
      (fun ω z => capital T z n ω)
      (jointly_measurable T n le_rfl).stronglyMeasurable
  · intro n
    have hi := jointly_integrable T ν n univ
    rw [Measure.restrict_univ] at hi
    exact hi.integral_prod_left
  intro i A hA
  unfold mixture
  have h0 := jointly_integrable T ν i A
  have h1 := jointly_integrable T ν (i+1) A
  rw [integral_integral_swap h1, integral_integral_swap h0]
  exact integral_mono h1.integral_prod_right h0.integral_prod_right fun z =>
    (trials_supermartingale T z).setIntegral_le (Nat.le_succ i) hA

theorem mixture_crossing (T : Trials μ F) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (ha : 0 < α) : μ.real {ω | ∃ n, 1/α ≤ mixture T ν n ω} ≤ α := by
  refine (ville_nat (mixture_supermartingale T ν) (one_div_pos.mpr ha)
    (fun _ _ => integral_nonneg (fun _ => (exp_pos _).le)) ?_).trans (by simp)
  simp [mixture, capital, centeredScore, retained, integral_const, measureReal_univ_eq_one]



def releaseValue (ν : Measure ℝ) (N S : ℝ) :=
  ∫ z, exp (z*S - N*z^2/2) ∂ν

omit [IsProbabilityMeasure μ] in
theorem value_dominated (T : Trials μ F) (n : ℕ) (ω : Ω)
    (hz : ∀ᵐ z ∂ν, 0 ≤ z) {β : ℝ} (hβ : meanScore T n ω ≤ β) :
    releaseValue ν (retained T n ω) (rawScore T n ω - β) ≤ mixture T ν n ω := by
  let f := fun z => exp (z * (rawScore T n ω - β) - retained T n ω * z^2/2)
  let g := fun z => capital T z n ω
  have hc : ∀ᵐ z ∂ν, f z ≤ g z := by
    filter_upwards [hz] with z h
    unfold f g capital
    rw [score_eq]
    exact exp_le_exp.mpr (sub_le_sub_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hβ _) h) _)
  have hg : Integrable g ν := by
    refine Integrable.of_bound (by unfold g capital; fun_prop) (exp (2*n))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact capital_uniform T n ω z
  have hf : Integrable f ν := by
    apply hg.mono (by unfold f; fun_prop)
    filter_upwards [hc] with z h
    simpa [f, g, capital, Real.norm_eq_abs] using h
  exact integral_mono_ae hf hg hc

/-- Only need transfer on the subset of false crossings with physical coverage.
The same proof accepts a deterministic tilt as a point mass. -/
theorem false_release (T : Trials μ F) (hz : ∀ᵐ z ∂ν, 0 ≤ z)
    {α : ℝ} (ha : 0 < α) (E C : Set Ω)
    (h : ∀ ω ∈ E ∩ C, ∃ n β, meanScore T n ω ≤ β ∧
      1/α ≤ releaseValue ν (retained T n ω) (rawScore T n ω - β)) :
    μ.real (E ∩ C) ≤ α := by
  refine le_trans (measureReal_mono ?_) (mixture_crossing T ν ha)
  intro ω hω
  obtain ⟨n,β,hβ,hc⟩ := h ω hω
  exact ⟨n, hc.trans (value_dominated T n ω hz hβ)⟩

theorem lifetime_release (T : ℕ → Trials μ F) (ν : ℕ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (hz : ∀ j, ∀ᵐ z ∂ν j, 0 ≤ z)
    (α : ℕ → ℝ) (ha : ∀ j, 0 < α j) (E : ℕ → Set Ω) (C : Set Ω)
    (h : ∀ j, ∀ ω ∈ E j ∩ C, ∃ n β, meanScore (T j) n ω ≤ β ∧
      1 / α j ≤ releaseValue (ν j) (retained (T j) n ω) (rawScore (T j) n ω - β))
    {b : ℝ} (hb : ∀ n, ∑ j ∈ Finset.range n, α j ≤ b) :
    μ.real ((⋃ j, E j) ∩ C) ≤ b := by
  rw [iUnion_inter]
  exact spending _ α (fun j => false_release (T j) (hz j) (ha j) _ _ (h j)) hb

end RenewableSelfRevision.Learning
