import RenewableSelfRevision.Energy.Pass
import RenewableSelfRevision.TraceWalk.Comparison
import RenewableSelfRevision.TraceWalk.Resource
import RenewableSelfRevision.TraceOperator.Schur
import RenewableSelfRevision.Robin.Rates

/-! The symmetric Rayleigh quotient on a fixed continuum trial function
at the physical clock. The upper bound on the mass holds for every start,
even if that start is off the lattice. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) {v : ι → ℝ} (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t B : ℝ} (hv : ∀ i, 0 < v i)
  (hD : Diagonal v D) (hg : Joint.Geometry G γ)

theorem power_limit {a : ℝ → ℝ} {b c : ℝ} (hc : 0 < c) (ht : 0 < t)
    (ha : Tendsto (fun B => c*B^2*(1-a B)) atTop (𝓝 b)) :
    Tendsto (fun B => (a B)^(horizon (t*c) B)) atTop (𝓝 (Real.exp (-b*t))) := by
  have hd : Tendsto (fun B => B^2*(a B-1)) atTop (𝓝 (-b/c)) := by
    refine (ha.neg.div_const c).congr fun B => ?_
    dsimp; field_simp; ring
  have h1 : Tendsto a atTop (𝓝 1) := by
    have hh := (hd.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add_const 1
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    field_simp; ring
  have he := (Upper.horizon_tendsto (mul_pos ht hc)).mul (Robin.unit_log h1 hd)
  rw [show t*c*(-b/c) = -b*t by field_simp] at he
  refine ((Real.continuous_exp.tendsto _).comp he).congr' ?_
  filter_upwards [h1.eventually_const_lt zero_lt_one,eventually_gt_atTop (0:ℝ)] with B hB hB'
  simp only [Function.comp_apply]
  rw [show (horizon (t*c) B:ℝ)/B^2*(B^2*Real.log (a B)) =
      (horizon (t*c) B:ℝ)*Real.log (a B) by field_simp,Real.exp_nat_mul,Real.exp_log hB]

include hv hg

theorem ray {f : Energy.Space ι} (hB : 0 < B) (hf : supported G f) (hn : ‖f‖ = 1) :
    discrete v m B⁻¹ f =
    clock v*B^2*(1-quotient (step v m hg.compact.measurableSet B) f) := by
  rw [discrete_eq,← rayleigh v m _ hB hv (fun x hx => hg.nn x hx : G ⊆ quadrant ι) hf,
    quotient,hn,one_pow,div_one]

theorem fixed_trial (ht : 0 < t) (f : Trial G) :
    Tendsto (fun B => (quotient (step v m hg.compact.measurableSet B) f.amp)^
      (horizon (t*clock v) B)) atTop (𝓝 (Real.exp (-bill v m f*t))) := by
  apply power_limit (TraceWalk.clock_pos v hv) ht
  refine ((step_limit m hv f).comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  exact ray m hv hg hB f.support f.unit

include hD

theorem uniform_mass (ht : 0 ≤ t) {r : ℝ} (hr : tilted D v m G t 0 < r) :
    ∀ᶠ B in atTop, ∀ x, mass v m G B (horizon (t*clock v) B) x ≤ r := by
  have hc := TraceWalk.clock_pos v hv
  have ha := upper_mass D v m hv hD hg (mul_nonneg ht hc.le) (le_refl 0)
    (r:=r) (by rwa [mul_div_cancel_right₀ _ hc.ne'])
  filter_upwards [ha] with B hB x
  by_cases hx : x ∈ G
  · exact (hB x (hg.nn x hx)).le
  have hz : mass v m G B (horizon (t*clock v) B) x = 0 := by
    cases horizon (t*clock v) B <;> rw [mass,if_neg hx]
  rw [hz]
  exact (TraceOperator.mass_nn v m hv _ _).trans (hB 0 le_rfl).le

theorem test_survival (ht : 0 < t) (f : Trial G) :
    Real.exp (-bill v m f*t) ≤ tilted D v m G t 0 := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  apply le_of_tendsto (fixed_trial m hv hg ht f)
  filter_upwards [uniform_mass D m hv hD hg ht.le hr,eventually_gt_atTop (0:ℝ)] with B hM hB
  have hq : G ⊆ quadrant ι := fun x hx => hg.nn x hx
  have ha := (orbit_sandwich _ (symmetric_step v m hg.compact.measurableSet B)
    (positive_step v m hg.compact.measurableSet B hv) (horizon (t*clock v) B) f.amp).1
  have hh := ha.trans (norm_mass v m hg.compact hB hv hq f.support _ hM)
  rwa [f.unit,mul_one,mul_one] at hh

end RenewableSelfRevision.Spectrum
