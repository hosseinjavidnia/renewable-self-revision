import RenewableSelfRevision.Nonlinear.Relax

/-! Exact finite-time comparison on the original compact survival set.
The inverse covariance cost is required only on that set. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology Metric
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {K H : ℝ≥0} {b c : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {T ε p q A R : ℝ}

theorem drift_injective (hs : Function.Surjective D) :
    Function.Injective (drift D) := by
  intro g k he
  suffices hh : drift D (g-k) = 0 by
    exact sub_eq_zero.mp (energy_zero D hs _ (by rw [energy_drift,hh,map_zero]))
  rw [← sub_eq_zero,drift,drift,← map_sub D] at he
  exact he

theorem change_near (hs : Function.Surjective D) (hb : Continuous b) (hc : Continuous c)
    (hG : IsCompact G) (ha : Change D b c G A) (hr : A < R) :
    ∃ ε > 0, Change D b c (cthickening ε G) R := by
  obtain ⟨U,hu⟩ := inverse_exists D hs
  have he : Continuous (fun x => (energy D (U (b x-c x)):ℝ)) :=
    (energy_continuous D).comp (U.continuous.comp (hb.sub hc))
  have hg : G ⊆ {x | (energy D (U (b x-c x)):ℝ) < R} := by
    intro x hx
    obtain ⟨g,hg,hg'⟩ := ha x hx
    have e := drift_injective D hs ((hu _).trans hg.symm)
    exact (show (energy D (U (b x-c x)):ℝ) < R by rw [e]; exact hg'.trans_lt hr)
  obtain ⟨ε,hε,h⟩ := hG.exists_cthickening_subset_open (isOpen_lt he continuous_const) hg
  exact ⟨ε,hε,fun x hx => ⟨_,hu _,(show (energy D (U (b x-c x)):ℝ) < R from h hx).le⟩⟩

theorem compare_prob (hs : Function.Surjective D) (hpq : p.HolderConjugate q)
    (hb : LipschitzWith K b) (hc : LipschitzWith H c) (hG : IsCompact G)
    (ha : Change D b c G A) (hT : 0 ≤ T) :
    prob D b G T ≤ exp ((p-1)*T*A/2) * (prob D c G T)^(1/q) := by
  have he : Continuous (fun r => exp ((p-1)*T*r/2) * (prob D c G T)^(1/q)) := by fun_prop
  refine ge_of_tendsto ((he.tendsto A).mono_left (nhdsWithin_le_nhds (s:=Ioi A))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨ε,hε,h⟩ := change_near D hs hb.continuous hc.continuous hG ha (show A < r from hr)
  exact finite_compare D hT hpq hb hc hG.isClosed hε h

variable {D}

theorem Change.symm (ha : Change D b c G A) : Change D c b G A := by
  intro x hx
  obtain ⟨g,hg,hg'⟩ := ha x hx
  refine ⟨-g,?_,?_⟩
  · rw [← neg_sub,← hg,drift,drift,← map_neg]
    rfl
  · simpa only [energy_real,ContinuousLinearMap.neg_apply,neg_sq] using
      (show (energy D g:ℝ) ≤ A from hg')

theorem change_bound (hs : Function.Surjective D) :
    ∃ C : ℝ, 0 < C ∧ ∀ b c : (κ → ℝ) → (κ → ℝ), ∀ G : Set (κ → ℝ), ∀ d : ℝ,
      (∀ x ∈ G, dist (b x) (c x) ≤ d) → Change D b c G (C*d^2) := by
  obtain ⟨C,hC,h⟩ := inverse_bound D hs
  refine ⟨C,hC,fun b c G d hd x hx => ?_⟩
  obtain ⟨g,hg,hg'⟩ := h (b x-c x)
  have he := hd x hx
  rw [dist_eq_norm_sub] at he
  exact ⟨g,hg,hg'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hC.le)⟩

end RenewableSelfRevision.Nonlinear
