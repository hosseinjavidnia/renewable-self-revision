import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.Linarith

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Set Filter Topology MeasureTheory ProbabilityTheory

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem halfPlane (h : ∀ᵐ x ∂μ, 0 ≤ x) :
    AnalyticOnNhd ℂ (complexMGF id μ) {z | z.re < 0} := by
  apply analyticOnNhd_complexMGF.mono
  intro z hz
  change z.re ∈ interior (integrableExpSet id μ)
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (gt_mem_nhds (show z.re < 0 from hz)) ?_
  intro a ha
  change Integrable (fun x : ℝ => Real.exp (a * x)) μ
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hx)

theorem atAxis (h : ∀ᵐ x ∂μ, 0 ≤ x) (t : ℝ) :
    Tendsto (fun u : ℝ => complexMGF id μ (t*Complex.I - u))
      (𝓝[>] 0) (𝓝 (charFun μ t)) := by
  rw [← complexMGF_id_mul_I]
  unfold complexMGF
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall (fun _ => by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [h] with x hx
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    change 0 < u at hu
    simp [mul_nonneg hu.le hx]
  · exact integrable_const _
  · refine Eventually.of_forall (fun x => ?_)
    have hh : Continuous (fun u : ℝ => Complex.exp ((t*Complex.I - u)*x)) := by fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem laplaceUnique (hm : ∀ᵐ x ∂μ, 0 ≤ x) (hn : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ t : ℝ, t < 0 → mgf id μ t = mgf id ν t) : μ = ν := by
  have he : Set.EqOn (complexMGF id μ) (complexMGF id ν) {z | z.re < 0} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (halfPlane hm) (halfPlane hn)
      ((convex_Iio (0:ℝ)).linear_preimage Complex.reLm).isPreconnected
      (z₀ := ((-1:ℝ):ℂ)) (by simp) ?_
    have hf : ∃ᶠ (x : ℝ) in 𝓝[≠] (-1), complexMGF id μ x = complexMGF id ν x := by
      refine Eventually.frequently ?_
      filter_upwards [(gt_mem_nhds (show (-1:ℝ) < 0 by norm_num) : ∀ᶠ x in 𝓝 (-1:ℝ), x < 0).filter_mono
        nhdsWithin_le_nhds] with x hx
      rw [complexMGF_ofReal,complexMGF_ofReal,h x hx]
    rw [frequently_iff_seq_forall] at hf ⊢
    obtain ⟨xs,ht,hx⟩ := hf
    refine ⟨fun n => xs n,?_,hx⟩
    rw [tendsto_nhdsWithin_iff] at ht ⊢
    refine ⟨(Complex.continuous_ofReal.tendsto _).comp ht.1,?_⟩
    filter_upwards [ht.2] with n hn'
    exact fun e => hn' (Complex.ofReal_injective e)
  apply Measure.ext_of_charFun
  ext1 t
  refine tendsto_nhds_unique ((atAxis hm t).congr' ?_) (atAxis hn t)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact he (by simp [show 0 < u from hu])

end RenewableSelfRevision.HistoricalDynamics
