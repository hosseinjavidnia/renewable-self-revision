/-
Released under the Apache 2.0 license in LICENSE.
The compact approximation step adapts an argument from mathlib,
FiniteMeasureExt.lean (Copyright (c) 2024 Jakob Stiefel).
Here a second, scalar polynomial approximation bounds the function everywhere.
-/
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Tactic.Linarith

/-! Uniform approximation in integral for a whole tight family at once. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Levy
open BoundedContinuousFunction MeasureTheory Filter
open scoped Topology ENNReal
variable {E : Type*} [TopologicalSpace E]

/-- Evaluate a polynomial while staying inside the original bounded algebra. -/
theorem polynomial_in_algebra {A : Subalgebra ℝ (E →ᵇ ℝ)}
    {g : E →ᵇ ℝ} (hg : g ∈ A) (p : Polynomial ℝ) :
    ∃ h ∈ A, ∀ x : E, (h : E →ᵇ ℝ) x = p.eval (g x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, hu, hpu⟩ := hp
    obtain ⟨v, hv, hqv⟩ := hq
    refine ⟨u+v, A.add_mem hu hv, ?_⟩
    intro x
    simp [hpu, hqv]
  | monomial n a =>
    refine ⟨a • g^n, A.smul_mem (A.pow_mem hg n) a, ?_⟩
    intro x
    simp [Polynomial.eval_monomial]

theorem clipped_approx {A : Subalgebra ℝ (E →ᵇ ℝ)}
    (hA : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (f : E →ᵇ ℝ) {K : Set E} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ h ∈ A, (∀ x ∈ K, ‖(h : E →ᵇ ℝ) x - f x‖ ≤ 2*r) ∧
      ∀ x, ‖h x - f x‖ ≤ 2*‖f‖+r := by
  obtain ⟨g', hg', hfg'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA f hK hr
  obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hg'
  let clip := fun x : ℝ => max (-‖f‖) (min ‖f‖ x)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖g‖) ‖g‖ clip
    (by unfold clip; fun_prop) r hr
  obtain ⟨h, hh, hval⟩ := polynomial_in_algebra hg p
  have hp' (x : E) : |h x - clip (g x)| < r := by
    rw [hval]
    exact hp _ (abs_le.mp (g.norm_coe_le_norm x))
  have hf (x : E) : -‖f‖ ≤ f x ∧ f x ≤ ‖f‖ := abs_le.mp (f.norm_coe_le_norm x)
  refine ⟨h, hh, ?_, ?_⟩
  · intro x hx
    have hgx : |g x - f x| < r := hfg' x hx
    obtain ⟨h1,h2⟩ := abs_lt.mp hgx
    obtain ⟨h3,h4⟩ := abs_lt.mp (hp' x)
    obtain ⟨h5,h6⟩ := hf x
    rw [Real.norm_eq_abs, abs_le]
    unfold clip at h3 h4
    cases le_total ‖f‖ (g x) with
    | inl hle =>
      rw [min_eq_left hle, max_eq_right (neg_le_self (norm_nonneg _))] at h3 h4
      constructor <;> linarith
    | inr hle =>
      rw [min_eq_right hle] at h3 h4
      cases le_total (-‖f‖) (g x) with
      | inl hlow =>
        rw [max_eq_right hlow] at h3 h4
        constructor <;> linarith
      | inr hlow =>
        rw [max_eq_left hlow] at h3 h4
        constructor <;> linarith
  · intro x
    obtain ⟨h1, h2⟩ := abs_lt.mp (hp' x)
    obtain ⟨h3, h4⟩ := hf x
    have h5 : -‖f‖ ≤ clip (g x) := le_max_left _ _
    have h6 : clip (g x) ≤ ‖f‖ := max_le (neg_le_self (norm_nonneg _)) (min_le_left _ _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

variable [MeasurableSpace E] [T2Space E] [BorelSpace E]

theorem uniform_integral_approx {A : Subalgebra ℝ (E →ᵇ ℝ)}
    (hA : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (f : E →ᵇ ℝ) {S : Set (Measure E)} (ht : IsTightMeasureSet S)
    {r : ℝ} (hr : 0 < r) :
    ∃ h ∈ A, ∀ P ∈ S, IsProbabilityMeasure P →
      |(∫ x, (h : E →ᵇ ℝ) x ∂P) - ∫ x, f x ∂P| ≤ 3*r := by
  let M := 2*‖f‖+r
  have hm : 0 < M := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (norm_nonneg _)) hr
  have hη := div_pos hr hm
  obtain ⟨K, hK, hK'⟩ :=
    IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht _ (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨h,hh,hin,hout⟩ := clipped_approx hA f hK hr
  refine ⟨h,hh,?_⟩
  intro P hP hprob
  have htail : P.real Kᶜ ≤ r / M := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK' P hP)).trans
      (ENNReal.toReal_ofReal hη.le).le
  have hbound : P.real Kᶜ * M ≤ r := (le_div_iff₀ hm).mp htail
  have hint : Integrable (fun x => h x - f x) P := (h.integrable P).sub (f.integrable P)
  have he := (norm_integral_sub_setIntegral_le (Eventually.of_forall hout)
    hK.measurableSet hint).trans hbound
  have hi := (norm_setIntegral_le_of_norm_le_const (f := fun x => h x - f x)
    (measure_lt_top P K) hin).trans
    (mul_le_of_le_one_right (by linarith : 0 ≤ 2*r) measureReal_le_one)
  rw [← integral_sub (h.integrable P) (f.integrable P), ← Real.norm_eq_abs]
  exact (norm_le_norm_sub_add (∫ x, h x - f x ∂P) (∫ x in K, h x - f x ∂P)).trans
    (by linarith)

theorem weak_of_real {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure E)) ∪ {(ν : Measure E)}))
    {A : Subalgebra ℝ (E →ᵇ ℝ)} (hA : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (hμ : ∀ g ∈ A, Tendsto (fun n => ∫ x, (g : E →ᵇ ℝ) x ∂(μ n)) l (𝓝 (∫ x, g x ∂ν))) :
    Tendsto μ l (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hr : 0 < ε/8 := by linarith
  obtain ⟨h,hh,hu⟩ := uniform_integral_approx hA f ht hr
  filter_upwards [Metric.tendsto_nhds.mp (hμ h hh) _ hr] with i hi
  have ha := hu (μ i) (Or.inl ⟨i,rfl⟩) inferInstance
  have hb := hu ν (Or.inr rfl) inferInstance
  rw [Real.dist_eq] at hi ⊢
  obtain ⟨h1,h2⟩ := abs_lt.mp hi
  obtain ⟨h3,h4⟩ := abs_le.mp ha
  obtain ⟨h5,h6⟩ := abs_le.mp hb
  apply abs_lt.mpr
  constructor <;> linarith

end RenewableSelfRevision.Levy
