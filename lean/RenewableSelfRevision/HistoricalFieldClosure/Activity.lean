import RenewableSelfRevision.HistoricalFieldClosure.CycleStationary

/-! The explicit W05 stationary lower bound using the local ligand average. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]

open HistoricalDynamics.Fields
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (w : Profile X) (φ : ι → Profile X)

def length := Real.sqrt (∑ i, ‖φ i‖ ^ 2)

theorem modal_bound (x : X) (y : ι → ℝ) :
    |(∑ i, y i • φ i) x| ≤ length φ * Real.sqrt (∑ i, y i ^ 2) := by
  rw [ContinuousMap.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖φ i‖) (fun i => |y i|)
  simp only [sq_abs] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((φ i).norm_coe_le_norm x) (abs_nonneg _)

variable [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
def signal := modal μ hk (fun _ : Unit => w) continuous_const φ
def read (z : E ι) := (signal w φ μ hk).read z.2

theorem signal_in (z : Unit × (ι → ℝ)) : (signal w φ μ hk).read z ∈ Ioo (0:ℝ) 1 :=
  occupied_range μ hk _

theorem read_test : Test (read w φ μ hk) :=
  ⟨(signal w φ μ hk).hc.measurable.comp measurable_snd,fun z =>
    ⟨(signal_in w φ μ hk z.2).1.le,(signal_in w φ μ hk z.2).2.le⟩⟩

theorem activity_lower {π₀ : Measure (E ι)} [IsProbabilityMeasure π₀]
    {l H : ℝ} (hl : ∀ x, l ≤ w x) (hH : 0 < H) (hi : Integrable V π₀)
    (he : (∫ z, V z ∂π₀) ≤ H) :
    ligand k (l-length φ * Real.sqrt (2*H)) / 2 ≤ ∫ z, read w φ μ hk z ∂π₀ := by
  refine stationary_lower Vpos hi hH (HistoricalDynamics.Fields.range hk _).1.le he
    (read_test w φ μ hk) ?_
  intro z hz
  let f := w + ∑ i, z.2.2 i • φ i
  have hh (x : X) : l-length φ * Real.sqrt (2*H) ≤ f x := by
    have hu := (modal_bound φ x z.2.2).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hz) (Real.sqrt_nonneg _))
    change _ ≤ w x + (∑ i, z.2.2 i • φ i) x
    linarith [(abs_le.mp hu).1,hl x]
  have e := integral_mono (integrable_const _) (int_signal μ hk f)
    (fun x => (strict hk).monotone (hh x))
  rw [integral_const,measureReal_univ_eq_one,one_smul] at e
  exact e

variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

theorem result [Nonempty ι] {a B l : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ (m i).a)
    (hb : 0 ≤ B) (hc : ∀ phase, ∑ i, c phase i ^ 2 ≤ B^2) (hl : ∀ x, l ≤ w x) :
    ∃ π₀ : Measure (E ι), IsProbabilityMeasure π₀ ∧ Stationary m c (signal w φ μ hk) hr π₀ ∧
      (∀ ν, IsProbabilityMeasure ν → Stationary m c (signal w φ μ hk) hr ν → ν = π₀) ∧
      0 < ligand k (l-length φ * Real.sqrt (2*K m a B)) / 2 ∧
      ligand k (l-length φ * Real.sqrt (2*K m a B)) / 2 ≤ ∫ z, read w φ μ hk z ∂π₀ := by
  obtain ⟨π₀,δ,ρ,hπ,hs,hi,he,hu,_⟩ := stationary m c (signal w φ μ hk) hr
    (fun z => (signal_in w φ μ hk z).2.le) (fun z => (signal_in w φ μ hk z).1)
    ha hm hb hc
  have hK : 0 < K m a B := add_pos_of_nonneg_of_pos (by positivity) (div_pos
    (Finset.sum_pos (fun i _ => sq_pos_of_pos (m i).hs) Finset.univ_nonempty) ha)
  exact ⟨π₀,hπ,hs,hu,half_pos (HistoricalDynamics.Fields.range hk _).1,
    activity_lower w φ μ hk hl hK hi he⟩

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
