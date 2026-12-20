import RenewableSelfRevision.Sparse.Coordinates

noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  {Q : Matrix S S ℝ} (H : Matrix S S ℝ) {μ : S → ℝ}

def tangent (Q H : Matrix S S ℝ) (μ : S → ℝ) :=
  potential Q μ (H *ᵥ 1) + (isolated H μ - 1) • (1 : S → ℝ)

theorem tangent_mean (hq : Stochastic Q) (h : Mixing Q μ) :
    μ ⬝ᵥ tangent Q H μ = isolated H μ - 1 := by
  rw [tangent,dotProduct_add,h.center _ hq,dotProduct_smul,h.total hq,smul_eq_mul,mul_one,zero_add]

theorem tangent_eq (hq : Stochastic Q) (h : Mixing Q μ) :
    fderiv ℝ (chart Q H μ) 0 (1,tangent Q H μ) = (1,0) := by
  rw [chart_deriv Q H μ hq]
  simp only [one_smul,tangent_mean H hq h,Prod.mk.injEq,true_and]
  rw [tangent,mulVec_add,mulVec_smul,hq.2,add_sub_add_right_eq_sub,h.poisson _ hq]
  ext i
  simp [isolated]

theorem chart_equiv (hq : Stochastic Q) (h : Mixing Q μ) :
    ∃ e : (ℝ × (S → ℝ)) ≃L[ℝ] (ℝ × (S → ℝ)),
      HasStrictFDerivAt (chart Q H μ) (e : _ →L[ℝ] _) 0 ∧ e.symm (1,0) = (1,tangent Q H μ) := by
  let D := fderiv ℝ (chart Q H μ) 0
  have hi : Function.Injective D := by
    apply (LinearMap.ker_eq_bot (f:=D.toLinearMap)).mp
    rw [eq_bot_iff]
    intro x hx
    change D x = 0 at hx
    unfold D at hx
    rw [chart_deriv Q H μ hq,Prod.mk_eq_zero] at hx
    have hz := hx.1
    rw [hx.1,zero_smul,sub_zero] at hx
    have hh := congrArg (fun y => μ ⬝ᵥ y) hx.2
    simp only [dotProduct_add,dotProduct_sub,dotProduct_mulVec,h.stationary,dotProduct_smul,
      h.total hq,smul_eq_mul,mul_one,sub_self,zero_add,dotProduct_zero] at hh
    have he := hx.2
    rw [hh,zero_smul,add_zero] at he
    have he' := h.harmonic _ (sub_eq_zero.mp he).symm
    rw [hh,zero_smul] at he'
    exact Prod.ext hz he'
  have hb : Function.Bijective D := ⟨hi,LinearMap.injective_iff_surjective.mp
    (show Function.Injective D.toLinearMap from hi)⟩
  let e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  refine ⟨e,(chart_analytic Q H μ).hasStrictFDerivAt,?_⟩
  exact e.symm_apply_eq.mpr (tangent_eq H hq h).symm

theorem local_solution (hq : Stochastic Q) (h : Mixing Q μ) :
    ∃ y : ℝ → S → ℝ, y 0 = 0 ∧ AnalyticAt ℝ y 0 ∧ HasDerivAt y (tangent Q H μ) 0 ∧
      ∀ᶠ p in 𝓝 0, mix Q H p *ᵥ shape μ (y p) = (1+μ ⬝ᵥ y p) • shape μ (y p) := by
  obtain ⟨e,hd,he⟩ := chart_equiv H hq h
  let f := chart Q H μ
  let g := hd.localInverse f e 0
  let j := ContinuousLinearMap.inl ℝ ℝ (S → ℝ)
  let k := ContinuousLinearMap.snd ℝ ℝ (S → ℝ)
  have hg : AnalyticAt ℝ g (f 0) :=
    (hd.toOpenPartialHomeomorph f).analyticAt_symm' (i := e)
      hd.mem_toOpenPartialHomeomorph_source (chart_analytic Q H μ) hd.hasFDerivAt.fderiv
  have hi : ∀ᶠ z in 𝓝 (f 0), f (g z) = z := hd.eventually_right_inverse
  have dg : HasFDerivAt g (e.symm : _ →L[ℝ] _) (f 0) := hd.to_localInverse.hasFDerivAt
  have hj : j 0 = f 0 := by rw [map_zero]; exact (chart_zero Q H μ hq).symm
  rw [← hj] at hg hi dg
  refine ⟨fun p => k (g (j p)),?_,(k.analyticAt _).comp' (hg.comp' (j.analyticAt _)),?_,?_⟩
  · have hg' : g (f 0) = 0 := hd.localInverse_apply_image
    dsimp only
    rw [hj,hg',map_zero]
  · have ht := dg.comp_hasDerivAt 0 j.hasDerivAt
    change HasDerivAt _ (e.symm (1,0)) 0 at ht
    rw [he] at ht
    exact k.hasFDerivAt.comp_hasDerivAt 0 ht
  filter_upwards [j.continuous.continuousAt.eventually hi] with t ht
  have h1 : (g (j t)).1 = t := congrArg Prod.fst ht
  have h2 : (1 + μ ⬝ᵥ k (g (j t))) • shape μ (k (g (j t))) -
      mix Q H (g (j t)).1 *ᵥ shape μ (k (g (j t))) = 0 := congrArg Prod.snd ht
  rw [h1] at h2
  exact (sub_eq_zero.mp h2).symm

end RenewableSelfRevision.Sparse
