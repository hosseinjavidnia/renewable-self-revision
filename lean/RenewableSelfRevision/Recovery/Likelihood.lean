import RenewableSelfRevision.Recovery.Wealth
import RenewableSelfRevision.JointLearning.Coupling
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Prefix
variable {ρ a d b : ℝ} [IsProbabilityMeasure μ]

/-- Every visible prefix has a positive, unobserved, no-switch realization.
The lower estimates on a block are given conditional on earlier events in
this realization. No conditioning on subsequent validity is needed. -/
theorem realized (E : ℕ → Set Ω) (b : ℕ → ℝ) (N : ℕ) {H Z : Set Ω}
    (h₀ : Z ⊆ E 0) (hN : E N ⊆ H)
    (hp : ∀ i < N, 0 < b i)
    (hs : ∀ i < N, b i*μ.real (Z ∩ E i) ≤ μ.real (Z ∩ E (i+1))) :
    0 < ∏ i ∈ Finset.range N, b i ∧
    (∏ i ∈ Finset.range N, b i)*μ.real Z ≤ μ.real (Z ∩ H) := by
  refine ⟨Finset.prod_pos (fun i hi => hp _ (Finset.mem_range.mp hi)),?_⟩
  suffices hh : ∀ k ≤ N, (∏ i ∈ Finset.range k, b i)*μ.real Z ≤ μ.real (Z ∩ E k) from
    (hh N le_rfl).trans (measureReal_mono (inter_subset_inter_right _ hN))
  intro k hk
  induction k with
  | zero => simp [inter_eq_self_of_subset_left h₀]
  | succ k ih =>
    rw [Finset.prod_range_succ,mul_comm _ (b k),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (hp k hk).le).trans (hs _ hk)

theorem odds {H Z : Set Ω} (hZ : MeasurableSet Z) (hH : MeasurableSet H)
    (hr : 0 < ρ) (hd : μ.real Z = exp (-d))
    (hf : ρ * μ.real Z ≤ μ.real (Z ∩ H)) :
    0 < μ.real H ∧ (cond μ H).real Zᶜ ≤ (1-exp (-d))/(exp (-d)*ρ) := by
  rw [hd] at hf
  have hh : exp (-d)*ρ ≤ μ.real H := by
    rw [mul_comm];exact hf.trans (measureReal_mono inter_subset_right)
  have he : 0 < μ.real H := lt_of_lt_of_le (by positivity) hh
  have hz : μ.real Zᶜ = 1-exp (-d) := by rw [measureReal_compl hZ,measureReal_univ_eq_one,hd]
  rw [conditional_ratio hH,←hz]
  exact ⟨he,div_le_div₀ measureReal_nonneg (measureReal_mono inter_subset_left)
    (by positivity) hh⟩

omit [IsProbabilityMeasure μ] in
theorem switch_last {ι : Type*} [Finite ι] (l D t : ι → ℝ)
    (hl : ∀ i, 0 < l i) (ht : ∀ i, 0 < t i) (hu : 0 < ε) :
    ∃ a : ℝ, a ∈ Ioo (0:ℝ) ε ∧ ∀ i, 2 * ((1-exp (-(a*D i)))/(exp (-(a*D i))*l i)) < t i := by
  have hh : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), ∀ i,
      2 * ((1-exp (-(a*D i)))/(exp (-(a*D i))*l i)) < t i := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun a => 2 * ((1-exp (-(a*D i)))/(exp (-(a*D i))*l i))) 0 :=
      by fun_prop (disch:=exact (mul_pos (exp_pos _) (hl _)).ne')
    exact (hc.eventually_lt continuousAt_const (by simpa using ht i)).filter_mono nhdsWithin_le_nhds
  exact ((eventually_mem_nhdsWithin.and ((gt_mem_nhds hu : ∀ᶠ x in 𝓝 (0:ℝ), x < ε
    ).filter_mono nhdsWithin_le_nhds)).and hh).exists

omit [IsProbabilityMeasure μ] in
theorem bias {x y : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) (hp : 0 ≤ p) :
    |(1-p)*x+p*y-x| ≤ 2*b*p := by
  rw [show (1-p)*x+p*y-x = (y-x)*p by ring,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans (by linarith)) hp

end Prefix
end RenewableSelfRevision.Recovery
