import RenewableSelfRevision.HistoricalFieldForward.Stable
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Gaussian
open HistoricalFieldPaths HistoricalFieldAudit Cycle
open scoped NNReal
variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Fintype ι]
    (G : Gate (Profile X × (ι → ℝ))) (P : Heat X) (m : ι → Mode) {r : ℝ} (hr : 0 < r)
    {β : ℝ} (hb : 0 < β) (g : Profile X) {w : Profile X} (hw : ∀ t ≥ 0, P.flow β g t w = w)
    (x : State (Fin 6) (Profile X) ι)
local notation "J" => Construction.law (channels hr) G (P.background β g) m 0

variable [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {κ : ℝ} (hk : 0 < κ) (φ : ι → Profile X)
include hw hb

theorem stochastic [Nonempty ι] :
    let gate := modal μ hk id continuous_id φ
    let a := ∫ y, gate.read (w,y) ∂equilibrium m
    a ∈ Ioo (0:ℝ) 1 ∧ ∀ᵐ z ∂Construction.law (channels hr) gate (P.background β g) m 0 x,
      ∀ j k : Fin 6, Tendsto (fun t => Pay.labels j k (Recorder.visits z t) / t)
        atTop (𝓝 (r*a/3)) := by
  let gate := modal μ hk id continuous_id φ
  let f (y : ι → ℝ) := gate.read (w,y)
  have hc : Continuous f := gate.hc.comp (continuous_const.prodMk continuous_id)
  have hf : HistoricalFieldAudit.Test f := ⟨hc.measurable,fun y => gate.bounds _⟩
  have hp (y) : f y ∈ Ioo (0:ℝ) 1 := occupied_range μ hk _
  have ha := strict_mean (equilibrium m) (integrable_const 0) (hf.int _)
    (Eventually.of_forall fun y => (hp y).1)
  have hu := strict_mean (equilibrium m) (hf.int _) (integrable_const 1)
    (Eventually.of_forall fun y => (hp y).2)
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at ha hu
  refine ⟨⟨ha,hu⟩,stable gate P m hr hb g hw x ha ?_
    (ergodic gate (P.background β g) m hr x hc hf)⟩
  intro u v z
  let e := ∑ j, z j • φ j
  refine (occupied_gap μ hk (u+e) (v+e)).trans ?_
  rw [add_sub_add_right_eq_sub]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem deterministic (m₀ : Empty → Mode) (x₀ : State (Fin 6) (Profile X) Empty)
    {U : ℝ} (hU : 0 ≤ U) (ha : linear μ w ∈ Ioc 0 U) :
    ∀ᵐ z ∂Construction.law (channels hr) (external μ hU) (P.background β g) m₀ 0 x₀,
      ∀ j k : Fin 6, Tendsto (fun t => Pay.labels j k (Recorder.visits z t) / t)
        atTop (𝓝 (r*linear μ w/3)) := by
  refine stable (external μ hU) P m₀ hr hb g hw x₀ ha.1 ?_ (Eventually.of_forall fun z => ?_)
  · intro u v _
    have hl := abs_le.mp (linear_gap μ u v)
    simp only [external,abs_le]
    constructor <;> grind [norm_nonneg]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [external,max_eq_right ha.1.le,min_eq_right ha.2,setIntegral_const,Real.volume_real_Ioc,
    sub_zero,max_eq_left ht.le,smul_eq_mul]
  field_simp

end Gaussian

end RenewableSelfRevision.HistoricalFieldForward
