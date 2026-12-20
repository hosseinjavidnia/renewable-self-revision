import RenewableSelfRevision.HistoricalFieldClosure.Innovation

/-! The W05 drift inequality for the actual projected transition kernel. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

namespace Channels
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

variable {a B : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ (m i).a)
    (hb : 0 ≤ B) (hc : ∀ phase, ∑ i, c phase i ^ 2 ≤ B^2)

include ha hm hb hc

theorem finite_step (x : State I X ι) {t : ℝ} (ht : 0 < t) :
    Integrable V (C.kernel G b m c t x) ∧
    (∫ y, V y ∂C.kernel G b m c t x) ≤ exp (-a*t)*V x +
      (1-exp (-a*t))*(1+a*t)^2*(B^2/a^2 + (∑ i, (m i).σ^2)/a) := by
  let μ := C.kernel G b m c t x
  let R := (1+a*t) * (exp (-2*a*t)*V x + t * ∑ i, (m i).σ^2)
      + (1+1/(a*t)) * (t^2*B^2)
  have he : (∫⁻ y, ENNReal.ofReal (V y) ∂μ) ≤ ENNReal.ofReal R := by
    refine le_trans (le_of_eq ((C.law G b m c).P_test (Noise.law ι) t x Vmeas.ennreal_ofReal)) ?_
    exact (lintegral_mono fun w => C.conditional_energy G b m c x w ha hb hc ht).trans
      (Noise.envelope_energy m ht ha hm B x.2.2)
  have hf : Integrable V μ := ⟨Vmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall Vpos)).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  have hp : 0 ≤ R := by have := Vpos x; unfold R; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall Vpos)] at he
  exact ⟨hf,single_drift ha ht (Vpos x) (by positivity)
    ((ENNReal.ofReal_le_ofReal_iff hp).mp he)⟩

theorem drift (x : State I X ι) {T : ℝ} (ht : 0 ≤ T) :
    Integrable V (C.kernel G b m c T x) ∧
    (∫ y, V y ∂C.kernel G b m c T x) ≤ exp (-a*T)*V x +
      (1-exp (-a*T))*(B^2/a^2 + (∑ i, (m i).σ^2)/a) := by
  have hi (s) (hs : 0 ≤ s) : Integrable V (C.kernel G b m c s x) := by
    rcases hs.eq_or_lt with rfl|hs
    · rw [C.initial]; exact integrable_dirac' Vmeas.stronglyMeasurable enorm_lt_top
    exact (C.finite_step G b m c ha hm hb hc x hs).1
  refine ⟨hi _ ht,?_⟩
  let f (s) := ∫ y, V y ∂C.kernel G b m c s x
  let K := B^2/a^2 + (∑ i, (m i).σ^2)/a
  have hz : f 0 = V x := by
    unfold f
    rw [C.initial,integral_dirac' _ _ Vmeas.stronglyMeasurable]
  rcases ht.eq_or_lt with rfl|ht
  · simpa only [mul_zero,exp_zero,one_mul,sub_self,zero_mul,add_zero] using hz.le
  rw [← hz]
  refine mesh_drift f (a:=a) (K:=K) ?_ ht
  intro s hs u hu
  have hsu := hi (s+u) (by linarith)
  unfold f
  rw [add_comm s u,C.compose G b m c hs hu.le] at hsu ⊢
  rw [Kernel.integral_comp hsu]
  let d := (1-exp (-a*u))*(1+a*u)^2*K
  have hi' := (hi _ hs).const_mul (exp (-a*u))
  have hl := integral_mono hsu.integral_comp
    (hi'.add (integrable_const d)) (fun y => (C.finite_step G b m c ha hm hb hc y hu).2)
  rw [integral_add' hi' (integrable_const _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul] at hl
  exact hl

end Channels
end RenewableSelfRevision.HistoricalFieldClosure
