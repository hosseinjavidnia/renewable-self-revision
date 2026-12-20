import RenewableSelfRevision.HistoricalFieldForward.WaveBound

/-! Transform of a phase-localized Fourier test with the phase held fixed. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Reaction
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)

open Wave
variable (p : I → ℂ) (ξ : ι → ℝ)

def mode (y : E) := p y.1 * ∏ j, wave (ξ j) (y.2.2 j)
def sym (y : E) (t : ℝ) := ∑ j, symbol (m j) (c y.1 j) (y.2.2 j) (ξ j) t
def gen (y : E) := ∑ j, Wave.gen (m j) (c y.1 j) (y.2.2 j) (ξ j)
def boundF (y : E) := 2 * ∑ j, coeff (m j) (c y.1 j) (y.2.2 j) (ξ j)

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] in
theorem mode_cont : Continuous (mode (X:=X) p ξ) := by
  have hp : Continuous p := continuous_of_discreteTopology
  unfold mode wave
  fun_prop

omit [Fintype I] in
theorem mode_test (hp : ∀ i, ‖p i‖ ≤ 1) : Test (mode (X:=X) p ξ) := by
  refine ⟨(mode_cont p ξ).measurable,fun y => ?_⟩
  simpa [mode,norm_mul,norm_prod,norm_wave] using hp y.1

theorem transform (y : E) {t : ℝ} (ht : 0 ≤ t) :
    frozenTest C G b m c (mode p ξ) t y = mode p ξ y * Complex.exp (sym m c ξ y t) := by
  let k (i : ι) (w : Path) := wave (ξ i) (Noise.move (m i) (c y.1 i) w 0 t (y.2.2 i))
  change (∫ w, p y.1 * ∏ i, k i (w i) ∂Measure.pi (fun _ : ι => Noise.BM)) = _
  rw [integral_const_mul,integral_fintype_prod_eq_prod k,mode,sym,Complex.exp_sum,mul_assoc,
    ← Finset.prod_mul_distrib]
  exact congrArg (p y.1 * ·) (Finset.prod_congr rfl fun j _ =>
    scalar (m j) (c y.1 j) (y.2.2 j) (ξ j) ⟨t,ht⟩)

theorem limit_free (y : E) :
    Tendsto (fun u : ℝ => u⁻¹ • (frozenTest C G b m c (mode p ξ) u y-mode p ξ y))
      (𝓝[>] 0) (𝓝 (mode p ξ y * gen m c ξ y)) := by
  have h : HasDerivAt (sym m c ξ y) (gen m c ξ y) 0 :=
    HasDerivAt.fun_sum (fun j _ => derivative _ _ _ _)
  have he := hasDerivAt_iff_tendsto_slope_zero.mp (h.cexp.const_mul (mode p ξ y))
  have hz : sym m c ξ y 0 = 0 := by simp [sym]
  simp only [zero_add,hz,Complex.exp_zero,one_mul,mul_one] at he
  refine (he.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from
    fun _ hu => ne_of_gt hu))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [transform C G b m c p ξ y (le_of_lt hu)]

theorem speed (hp : ∀ i, ‖p i‖ ≤ 1) {u : ℝ} (hu : 0 < u) (y : E) :
    ‖u⁻¹ • (frozenTest C G b m c (mode p ξ) u y-mode p ξ y)‖ ≤ boundF m c ξ y := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_le_iff₀ hu,
    transform C G b m c p ξ y hu.le,← mul_sub_one,norm_mul,mul_comm u]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mode_test p ξ hp).2 y)).trans
    (many m (c y.1) y.2.2 ξ hu.le)

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
