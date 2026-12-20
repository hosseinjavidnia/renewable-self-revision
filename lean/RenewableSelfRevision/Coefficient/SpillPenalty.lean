import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-!
# Taking the spill penalty to infinity with arbitrary starting positions

The sample space may carry a singular path law. Only measurability on the sample side,
closed acceptance in the starting point and continuous nonnegative spill are used.
-/

namespace RenewableSelfRevision.Coefficient
open Filter MeasureTheory Topology

variable {X Ω : Type*}

noncomputable def penalizedWeight (A : Set Ω) (b g : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  A.indicator fun ω => g ω * Real.exp (-(n * b ω))

theorem penalizedWeight_bounds (A : Set Ω) (b g : Ω → ℝ) (n : ℕ) (ω : Ω)
    (hb : 0 ≤ b ω) (hg : 0 ≤ g ω) :
    0 ≤ penalizedWeight A b g n ω ∧ penalizedWeight A b g n ω ≤ g ω := by
  by_cases h : ω ∈ A
  · rw [penalizedWeight, Set.indicator_of_mem h]
    exact ⟨mul_nonneg hg (Real.exp_nonneg _), mul_le_of_le_one_right hg
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hb)))⟩
  · rw [penalizedWeight, Set.indicator_of_notMem h]
    exact ⟨le_rfl, hg⟩

variable [TopologicalSpace X]

/-- Off the limiting no-spill event, the penalized weights tend to zero along any
convergent sequence of starts, even if acceptance depends on the start. -/
theorem penalty_vanishes (A : X → Set Ω) (b : X → Ω → ℝ) (g : Ω → ℝ) (ω : Ω)
    (hA : IsClosed {x | ω ∈ A x}) (hb : Continuous fun x => b x ω)
    (hb₀ : ∀ x, 0 ≤ b x ω) (hg : 0 ≤ g ω)
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x))
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h : ω ∉ A x ∩ {ω | b x ω = 0}) :
    Tendsto (fun k => penalizedWeight (A (u k)) (b (u k)) g (n k) ω) atTop (𝓝 0) := by
  by_cases hx : ω ∈ A x
  · have hp : 0 < b x ω := lt_of_le_of_ne (hb₀ x) fun he => h ⟨hx, he.symm⟩
    have hc : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    have hprod := hc.atTop_mul_pos hp ((hb.tendsto x).comp hu)
    have hlim := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)).const_mul
      (g ω)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => (penalizedWeight_bounds _ _ _ _ _ (hb₀ (u k)) hg).1) ?_
    intro k
    change penalizedWeight (A (u k)) (b (u k)) g (n k) ω ≤ g ω * Real.exp (-(n k * b (u k) ω))
    by_cases hmem : ω ∈ A (u k)
    · rw [penalizedWeight, Set.indicator_of_mem hmem]
    · rw [penalizedWeight, Set.indicator_of_notMem hmem]
      exact mul_nonneg hg (Real.exp_nonneg _)
  · have he : ∀ᶠ k in atTop, ω ∉ A (u k) :=
      hu.eventually (hA.isOpen_compl.mem_nhds hx)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with k hk
    exact (Set.indicator_of_notMem hk _).symm


variable [MeasurableSpace Ω] [CompactSpace X] [FirstCountableTopology X]

/-- Every strict upper bound for all no-spill masses bounds all sufficiently large
penalized masses uniformly over the compact starting domain. -/
theorem uniform_penalty_bound (μ : Measure Ω) (A : X → Set Ω) (b : X → Ω → ℝ) (g : Ω → ℝ)
    (hA : ∀ ω, IsClosed {x | ω ∈ A x}) (hAm : ∀ x, MeasurableSet (A x))
    (hb : ∀ ω, Continuous fun x => b x ω) (hbm : ∀ x, Measurable (b x))
    (hb₀ : ∀ x ω, 0 ≤ b x ω) (hg : ∀ ω, 0 ≤ g ω)
    (hgm : Measurable g) (hgi : Integrable g μ)
    {M : ℝ} (hM : ∀ x, (∫ ω, (A x ∩ {ω | b x ω = 0}).indicator g ω ∂μ) < M) :
    ∀ᶠ n : ℕ in atTop, ∀ x, (∫ ω, penalizedWeight (A x) (b x) g n ω ∂μ) < M := by
  classical
  by_contra h
  rw [eventually_atTop] at h
  push_neg at h
  choose n hn u hu using h
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq u
  have hn' : Tendsto (n ∘ φ) atTop atTop :=
    tendsto_atTop_mono hn tendsto_id |>.comp hφ.tendsto_atTop
  let E := A x ∩ {ω | b x ω = 0}
  let f (k : ℕ) := penalizedWeight (A (u (φ k))) (b (u (φ k))) g (n (φ k))
  let r (k : ℕ) := Eᶜ.indicator (f k)
  have he : MeasurableSet E := (hAm x).inter (measurableSet_eq_fun (hbm x) measurable_const)
  have hf (k : ℕ) : Measurable (f k) :=
    (hgm.mul ((measurable_const.mul (hbm _)).neg.exp)).indicator (hAm _)
  have hr (k : ℕ) : Measurable (r k) := (hf k).indicator he.compl
  have hfb (k : ℕ) (ω : Ω) : 0 ≤ f k ω ∧ f k ω ≤ g ω :=
    penalizedWeight_bounds _ _ _ _ _ (hb₀ _ _) (hg _)
  have hrb (k : ℕ) (ω : Ω) : ‖r k ω‖ ≤ g ω := by
    by_cases hw : ω ∈ E
    · simp [r, hw, hg]
    · simpa [r, hw, Real.norm_eq_abs, abs_of_nonneg (hfb k ω).1] using (hfb k ω).2
  have hrl (ω : Ω) : Tendsto (fun k => r k ω) atTop (𝓝 0) := by
    by_cases hw : ω ∈ E
    · simp [r, hw]
    · have hvan := penalty_vanishes A b g ω (hA ω) (hb ω) (fun y => hb₀ y ω)
        (hg ω) hlim hn' hw
      simpa only [r, Set.indicator_of_mem (Set.mem_compl hw)] using hvan
  have hconv := tendsto_integral_of_dominated_convergence (μ := μ) (F := r)
    (f := fun _ => 0) g (fun k => (hr k).aestronglyMeasurable) hgi
    (fun k => ae_of_all _ (hrb k)) (ae_of_all _ hrl)
  rw [integral_zero] at hconv
  obtain ⟨k, hk⟩ := (hconv.eventually_lt_const (sub_pos.mpr (hM x))).exists
  have hri : Integrable (r k) μ := hgi.mono' (hr k).aestronglyMeasurable
    (ae_of_all _ (hrb k))
  have hei := hgi.indicator he
  have hind : f k ≤ E.indicator g + r k := by
    intro ω
    by_cases hw : ω ∈ E
    · simpa [r, hw] using (hfb k ω).2
    · simp [r, hw]
  have hi := integral_mono_of_nonneg (μ := μ) (f := f k)
    (ae_of_all _ fun ω => (hfb k ω).1) (hei.add hri) (ae_of_all _ hind)
  simp only [Pi.add_apply, integral_add hei hri] at hi
  exact (hu (φ k)).not_gt (hi.trans_lt (by
    change (∫ ω, E.indicator g ω ∂μ) + (∫ ω, r k ω ∂μ) < M
    change (∫ ω, r k ω ∂μ) < M - (∫ ω, E.indicator g ω ∂μ) at hk
    linarith))

end RenewableSelfRevision.Coefficient
