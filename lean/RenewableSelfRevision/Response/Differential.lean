import RenewableSelfRevision.Predictor.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]

def linearFlow (Q U : Matrix S S ℝ) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, hybrid Q U Q t s

theorem difference (Q R : Matrix S S ℝ) (t : ℝ) :
    flow Q t - flow R t = ∫ s in (0:ℝ)..t, hybrid Q (Q-R) R t s := by
  have hh (s : ℝ) : HasDerivAt (hybrid Q 1 R t) (hybrid Q (Q-R) R t s) s := by
    simpa [hybrid] using hybrid_deriv Q 1 R t s
  have hc : Continuous (hybrid Q (Q-R) R t) := continuous_iff_continuousAt.mpr
    (fun s => (hybrid_deriv Q (Q-R) R t s).continuousAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh s)
    (hc.intervalIntegrable ..)]
  simp [hybrid,flow_zero]

theorem directional_flow (Q U : Matrix S S ℝ) (t : ℝ) :
    HasDerivAt (fun h : ℝ => flow (Q + h • U) t) (linearFlow Q U t) 0 := by
  let f := fun h : ℝ => hybrid (Q+h • U) U Q t
  have hc : Continuous f.uncurry := by
    unfold Function.uncurry f hybrid flow
    fun_prop
  have he := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=MeasureTheory.volume) hc 0 t).continuousAt (x:=0)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h0 : (∫ s in (0:ℝ)..t, f 0 s) = linearFlow Q U t := by simp [f,linearFlow]
  rw [← h0]
  refine (he.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  simp only [zero_add,zero_smul,add_zero,difference,add_sub_cancel_left]
  simp only [f,hybrid,mul_smul_comm,smul_mul_assoc,intervalIntegral.integral_smul,
    inv_smul_smul₀ hn]

theorem differentiable_flow (t : ℝ) :
    Differentiable ℝ (fun Q : Matrix S S ℝ => flow Q t) :=
  fun Q => (NormedSpace.exp_analytic (𝕂:=ℝ) (t • Q)).differentiableAt.comp Q
    ((differentiableAt_id).const_smul t)

theorem fderiv_flow (Q U : Matrix S S ℝ) (t : ℝ) :
    fderiv ℝ (fun R => flow R t) Q U = linearFlow Q U t := by
  have hh : HasDerivAt (fun h : ℝ => Q+h • U) U 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const U).const_add Q
  have hf := ((differentiable_flow (S:=S) t) _).hasFDerivAt.comp_hasDerivAt 0 hh
  simpa using hf.unique (directional_flow Q U t)


variable {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def margins (ν : S → ℝ) (v : I → S → ℝ) :
    Matrix S S ℝ →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.toContinuousLinearMap {
    toFun := fun P => WithLp.toLp 2 (fun i => payoff ν P (v i))
    map_add' := by
      intro A B
      ext i
      simp [payoff,Matrix.add_mulVec,mul_add,sum_add_distrib]
    map_smul' := by
      intro r A
      ext i
      simp [payoff,Matrix.smul_mulVec,mul_left_comm r,Finset.mul_sum] }

def physical (ν : S → ℝ) (Q : E → Matrix S S ℝ) (v : I → S → ℝ) (t : ℝ)
    (x : E) := margins ν v (flow (Q x) t)

theorem entries {Q : E → Matrix S S ℝ} {x : E}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => Q y i j) x) :
    DifferentiableAt ℝ Q x := by
  let L : (S → S → ℝ) →L[ℝ] Matrix S S ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.differentiableAt.comp x
    (show DifferentiableAt ℝ (fun y i j => Q y i j) x from
      differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (h i))

theorem sensitivity (ν : S → ℝ) (v : I → S → ℝ) (t : ℝ)
    {Q : E → Matrix S S ℝ} {x : E}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => Q y i j) x) :
    DifferentiableAt ℝ (physical ν Q v t) x ∧
    ∀ d i, fderiv ℝ (physical ν Q v t) x d i =
      payoff ν (linearFlow (Q x) (fderiv ℝ Q x d) t) (v i) := by
  have hh := (margins ν v).hasFDerivAt.comp x
    (((differentiable_flow (S:=S) t) _).hasFDerivAt.comp x (entries h).hasFDerivAt)
  refine ⟨hh.differentiableAt,fun d i => ?_⟩
  unfold physical
  rw [show (fun x => margins ν v (flow (Q x) t)) =
      (margins ν v) ∘ ((fun R => flow R t) ∘ Q) from rfl,hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply,fderiv_flow]
  rfl

theorem rank_bound {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (J : A →L[ℝ] B) :
    Module.finrank ℝ (LinearMap.range J.toLinearMap) ≤
      min (Module.finrank ℝ B) (Module.finrank ℝ A) :=
  le_min (Submodule.finrank_le _) (LinearMap.finrank_range_le _)

theorem pullback {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace A] [CompleteSpace B]
    {J : A →L[ℝ] B} {F : A → B} {φ : B → ℝ} {x : A} {g : B}
    (hf : HasFDerivAt F J x) (hg : HasGradientAt φ g (F x)) :
    HasGradientAt (φ ∘ F) (ContinuousLinearMap.adjoint J g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : InnerProductSpace.toDual ℝ A (ContinuousLinearMap.adjoint J g) =
      (InnerProductSpace.toDual ℝ B g).comp J := by
    ext d
    exact ContinuousLinearMap.adjoint_inner_left ..
  rw [he]
  exact hg.hasFDerivAt.comp x hf

end RenewableSelfRevision.Response

