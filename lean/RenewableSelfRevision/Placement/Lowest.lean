import RenewableSelfRevision.Placement.Weak

/-! A nonnegative normalized mode is the ground state. Subtract its
orthogonal projection from an actual minimizer and apply the signed
Rayleigh inequality. The projection is nonzero by positivity. -/
noncomputable section
namespace RenewableSelfRevision.Placement
open Set MeasureTheory Filter Energy Ground
open scoped Classical RealInnerProductSpace
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)} {γ : ℝ} {v : ι → ℝ} {b : ℝ}
    (hg : Joint.Geometry G γ) (hv : ∀ i, 0 < v i) (f g : Trial G)

include hg hv in
theorem overlap (hm : Lowest v g) : ⟪f.amp,g.amp⟫ ≠ 0 := by
  intro he
  rw [Energy.inner_eq] at he
  have hn : 0 ≤ᵐ[volume] fun x => f.amp x * g.amp x := by
    filter_upwards [(Lp.coeFn_nonneg f.amp).mpr f.nn,(Lp.coeFn_nonneg g.amp).mpr g.nn]
      with x hf hg'
    exact mul_nonneg hf hg'
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn
    ((Lp.memLp f.amp).integrable_mul (Lp.memLp g.amp))).mp he
  have hh : ∀ᵐ x ∂volume, x ∉ frontier G := by
    rw [ae_iff]
    simpa using hg.convex.addHaar_frontier (volume : Measure (ι → ℝ))
  have hs : f.amp = 0 := by
    apply Lp.ext
    filter_upwards [hz,hh,Ground.positive hg hv g hm,f.support,
      Lp.coeFn_zero ℝ 2 (volume : Measure (ι → ℝ))] with x hx h1 h2 h3 h4
    rw [h4]
    by_cases h : x ∈ G
    · have h' : x ∈ interior G := by
        by_contra ht
        exact h1 ⟨subset_closure h,ht⟩
      exact (mul_eq_zero.mp hx).resolve_right (h2 h').ne'
    exact h3 h
  have hu := f.unit
  rw [hs,norm_zero] at hu
  exact zero_ne_one hu

theorem polarized (v : ι → ℝ) (c : ℝ) :
    energy v (g.diff - c • f.diff) = cost v g -
      2*c*(∑ i, v i/2 * ⟪f.diff i,g.diff i⟫) + c^2 * cost v f := by
  simp only [cost,energy,Pi.sub_apply,Pi.smul_apply,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sub_sq_real,real_inner_comm,real_inner_smul_left,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

namespace Wave
variable (W : Wave G v b)
include hv

theorem lowest : Lowest v (W.trial hg) := by
  let D := data hg.compact (fun x hx => hg.nn x hx : G ⊆ quadrant ι) hg.pos
    (fun x hx => hg.down _ hg.box _ hx.1 hx.2) hv
  obtain ⟨g,hm⟩ := Trace.exists_ground D
  let f := W.trial hg
  let c := ⟪f.amp,g.amp⟫
  have hp : 0 < c^2 := sq_pos_of_ne_zero (overlap hg hv f g hm)
  have he := signed_lower hv (f:=g) hm
    (sub_support g.support (show supported G (c • f.amp) from by
      filter_upwards [f.support,Lp.coeFn_smul c f.amp] with x hx he hn
      rw [he,Pi.smul_apply,hx hn,smul_zero]))
    (HasGrad.sub g.deriv (HasGrad.smul c f.deriv))
  rw [norm_sub_sq_real,real_inner_comm,real_inner_smul_left,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,f.unit,g.unit,polarized,show
      (∑ i, v i/2 * ⟪f.diff i,g.diff i⟫) = b*c from W.pairing hg g,
      show cost v f = b from W.cost_eq hg] at he
  change cost v g * ((1:ℝ)^2 - 2 * (c*c) + c^2*1^2) ≤ _ at he
  have hb : b ≤ cost v g := (mul_le_mul_iff_left₀ hp).mp (by linarith)
  intro j
  rw [W.cost_eq hg]
  exact hb.trans (hm j)

theorem identify (hm : Lowest v g) : g = W.trial hg :=
  Ground.unique_trial hg hv _ _ hm (W.lowest hg hv)

end Wave
end RenewableSelfRevision.Placement
