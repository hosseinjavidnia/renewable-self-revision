import RenewableSelfRevision.HistoricalFieldClosure.Strong
import Mathlib.Probability.Martingale.Basic

/-! Marginal and centered two-time integrals on each deterministic-start realization. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
namespace Stopping
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}

open HistoricalFieldAudit
variable [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {P : ℝ → Kernel E E} [∀ t, IsMarkovKernel (P t)] {X : Ω → ℝ → E}

theorem marginal (h : Realization μ ℱ X P)
    {x : E} (hx : ∀ᵐ ω ∂μ, X ω 0 = x) {t : ℝ} (ht : 0 ≤ t) :
    μ.map (fun ω => X ω t) = P t x := by
  have hm : Measurable (fun ω => X ω t) := h.1.comp (measurable_id.prodMk measurable_const)
  refine determine fun f hf hp => ?_
  have h₀ : Test f := ⟨hf.measurable,hp⟩
  have h₁ : Test (fun ω => f (X ω t)) := ⟨hf.measurable.comp hm,fun _ => hp _⟩
  have e := h.2.2 0 t le_rfl ht univ MeasurableSet.univ f hf hp
  rw [zero_add,setIntegral_univ,setIntegral_univ] at e
  have he : (∫ ω, ∫ z, f z ∂P t (X ω 0) ∂μ) = ∫ z, f z ∂P t x := by
    refine Eq.trans (integral_congr_ae (g:=fun _ => ∫ z, f z ∂P t x) ?_) ?_
    · filter_upwards [hx] with ω hw
      rw [hw]
    simp
  rw [lintegral_map hf.measurable.ennreal_ofReal hm,
    ← ofReal_integral_eq_lintegral_ofReal (h₁.int _) (Eventually.of_forall fun ω => (hp _).1),
    ← ofReal_integral_eq_lintegral_ofReal (h₀.int _) (Eventually.of_forall fun ω => (hp _).1),
    e,he]

omit [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E] in
theorem centered {f g k : Ω → ℝ} (s : ℝ) (hf : Test f) (hg : Test g) (hk : Test k)
    (hf' : Measurable[ℱ s] f) (hk' : Measurable[ℱ s] k)
    (eq : ∀ B : Set Ω, MeasurableSet[ℱ s] B → (∫ ω in B, g ω ∂μ) = ∫ ω in B, k ω ∂μ)
    (L : ℝ) :
    (∫ ω, (f ω-L)*(g ω-L) ∂μ) = ∫ ω, (f ω-L)*(k ω-L) ∂μ := by
  let F (ω) := f ω-L
  let G (ω) := g ω-L
  let H (ω) := k ω-L
  have hi : Integrable G μ := (hg.int μ).sub (integrable_const L)
  have hj : Integrable H μ := (hk.int μ).sub (integrable_const L)
  have hm : StronglyMeasurable[ℱ s] F := (hf'.sub measurable_const).stronglyMeasurable
  have hu : Integrable (F*G) μ := hi.bdd_mul
    (hf.1.sub measurable_const).aestronglyMeasurable ⟨1+|L|,fun ω => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add_right ((abs_of_nonneg (hf.2 ω).1).le.trans
        (hf.2 ω).2) _)⟩
  have he := ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hi
    (g:=H) (fun _ _ _ => hj.integrableOn) (fun B hB _ => by
      unfold G H
      rw [integral_sub (hk.int _) (integrable_const _),
        integral_sub (hg.int _) (integrable_const _),eq B hB])
    (hk'.sub measurable_const).stronglyMeasurable.aestronglyMeasurable
  refine Eq.trans (integral_condExp (f:=F*G) (ℱ.le s)).symm ?_
  refine integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hm hu hi).trans ?_)
  filter_upwards [he] with ω hw
  exact congrArg (F ω * ·) hw.symm

end Stopping
end RenewableSelfRevision.HistoricalFieldClosure
