import RenewableSelfRevision.HistoricalFieldClosure.Generator

/-! Exact profile bounds and deterministic relaxation under continuous sources. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Heat
open MeasureTheory Filter Set Topology Real

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : Heat K)

theorem flow_apply (β : ℝ) (g : Profile K) (t : ℝ) (f : Profile K) (x : K) :
    P.flow β g t f x = exp (-β*t) * P.T t f x +
      ∫ s in (0:ℝ)..t, exp (-β*s) * P.T s g x := by
  let L : Profile K →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  change L (P.flow β g t f) = _
  rw [flow,map_add,← L.intervalIntegral_comp_comm ((P.damp_cont β g).intervalIntegrable _ _)]
  rfl

theorem scalar_integral {β : ℝ} (hb : 0 < β) (t a : ℝ) :
    (∫ s in (0:ℝ)..t, exp (-β*s) * a) = (1-exp (-β*t))*(a/β) := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hb.ne'),
    integral_exp,mul_zero,exp_zero,smul_eq_mul]
  field_simp
  ring

theorem source_bounds {β t : ℝ} (hb : 0 < β) (ht : 0 ≤ t)
    {g : Profile K} {a b : ℝ} (hg : ∀ x, g x ∈ Icc a b) (x : K) :
    (∫ s in (0:ℝ)..t, exp (-β*s) * P.T s g x) ∈
      Icc ((1-exp (-β*t))*(a/β)) ((1-exp (-β*t))*(b/β)) := by
  have hc : Continuous (fun s => exp (-β*s) * P.T s g x) :=
    (show Continuous (fun s => exp (-β*s)) by fun_prop).mul
      ((ContinuousMap.evalCLM ℝ x : Profile K →L[ℝ] ℝ).continuous.comp (P.strong g))
  rw [← scalar_integral hb t a,← scalar_integral hb t b]
  exact ⟨intervalIntegral.integral_mono_on ht
      ((show Continuous (fun s => exp (-β*s)*a) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) (fun s hs =>
        mul_le_mul_of_nonneg_left (P.interval hs.1 hg x).1 (exp_pos _).le),
    intervalIntegral.integral_mono_on ht (hc.intervalIntegrable _ _)
      ((show Continuous (fun s => exp (-β*s)*b) by fun_prop).intervalIntegrable _ _)
      (fun s hs => mul_le_mul_of_nonneg_left (P.interval hs.1 hg x).2 (exp_pos _).le)⟩

theorem profile_bounds {β : ℝ} (hb : 0 < β) {g f : Profile K} {a : ℝ} (ha : 0 < a)
    (hg : ∀ x, a ≤ g x) (hf : ∀ x, 0 ≤ f x)
    {t₀ t : ℝ} (h0 : 0 ≤ t₀) (ht : t₀ ≤ t) (x : K) :
    P.flow β g t f x ∈ Icc (a*(1-exp (-β*t₀))/β) (max ‖f‖ (‖g‖/β)) := by
  have hl := h0.trans ht
  have bound (u : Profile K) (y) : u y ≤ ‖u‖ :=
    (le_abs_self _).trans (u.norm_coe_le_norm y)
  have he := P.source_bounds hb hl (g:=g) (a:=a) (b:=‖g‖)
    (fun y => ⟨hg y,bound _ y⟩) x
  have hu := P.interval hl (f:=f) (u:=0) (v:=‖f‖) (fun y => ⟨hf y,bound _ y⟩) x
  have h1 : exp (-β*t) ≤ exp (-β*t₀) := exp_le_exp.mpr (by nlinarith)
  have h2 : exp (-β*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  rw [P.flow_apply]
  constructor
  · have hd := mul_le_mul_of_nonneg_right (sub_le_sub_left h1 1) (div_pos ha hb).le
    rw [show a*(1-exp (-β*t₀))/β = (1-exp (-β*t₀))*(a/β) by ring]
    exact (hd.trans he.1).trans (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le hu.1))
  · let M := max ‖f‖ (‖g‖/β)
    have h3 := hu.2.trans (show ‖f‖ ≤ M from le_max_left ..)
    have h4 : ‖g‖/β ≤ M := le_max_right ..
    have hl' := mul_le_mul_of_nonneg_left h3 (exp_pos (-β*t)).le
    have hu' := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h2)
    exact (add_le_add hl' (he.2.trans hu')).trans_eq (by unfold M; ring)

theorem positive_lower {a β t₀ : ℝ} (ha : 0 < a) (hb : 0 < β) (ht : 0 < t₀) :
    0 < a*(1-exp (-β*t₀))/β :=
  div_pos (mul_pos ha (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith)))) hb

theorem relaxation {β : ℝ} {g y : Profile K} (hy : P.Generator y (β • y - g))
    (f : Profile K) {t : ℝ} (ht : 0 ≤ t) :
    ‖P.flow β g t f - y‖ ≤ exp (-β*t)*‖f-y‖ := by
  have he := P.stability β g ht f y
  rwa [(P.resolvent β g y).mp hy t ht] at he

end RenewableSelfRevision.HistoricalFieldClosure.Heat
