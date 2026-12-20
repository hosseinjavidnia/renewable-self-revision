import RenewableSelfRevision.HistoricalFieldForward.Clock

/-! Exact real balance equation for any material region, including the
absorbing mature class. -/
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

def flag (J : Set I) := J.indicator (fun _ => (1:ℝ))
def flow (J : Set I) (y : E) :=
  (M).h y * (flag J (C.go y.1) - flag J y.1) +
  (M).d y * (flag J (C.loss y.1) - flag J y.1)

theorem flow_cont (J : Set I) : Continuous (flow C G J) := by
  have hh : Continuous (M).h := C.h_cont G
  have hw : Continuous (M).d :=
    (show Continuous C.ω from continuous_of_discreteTopology).comp continuous_fst
  have he (f : I → I) : Continuous (fun y : E => flag J (f y.1)) :=
    (show Continuous (flag J ∘ f) from continuous_of_discreteTopology).comp continuous_fst
  exact (hh.mul ((he _).sub (he id))).add (hw.mul ((he _).sub (he id)))

theorem flow_bound (J : Set I) (x : E) : ‖(flow C G J x : ℂ)‖ ≤ (M).B := by
  have h (i j : I) : |flag J i - flag J j| ≤ 1 := by
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp [flag,hi,hj]
  rw [Complex.norm_real,Real.norm_eq_abs,flow]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ((M).pos _),abs_of_nonneg ((M).nonneg _)]
  exact (add_le_add (mul_le_of_le_one_right ((M).pos _) (h _ _))
    (mul_le_of_le_one_right ((M).nonneg _) (h _ _))).trans ((M).bound _)

theorem balance (x : E) (J : Set I) {t : ℝ} (ht : 0 ≤ t) :
    (C.kernel G b m c t x).real {y | y.1 ∈ J} = flag J x.1 +
      ∫ s in Ioc 0 t, ∫ y, flow C G J y ∂C.kernel G b m c s x := by
  let f (y : E) : ℂ := flag J y.1
  let d (y : E) : ℂ := flow C G J y
  have hc : Continuous f :=
    Complex.continuous_ofReal.comp
      ((show Continuous (flag J) from continuous_of_discreteTopology).comp continuous_fst)
  have hf : Test f := ⟨hc.measurable,fun y => by
    by_cases hy : y.1 ∈ J <;> simp [f,flag,hy]⟩
  have hF (u y) : frozenTest C G b m c f u y = f y := by
    change (∫ _ : ι → Path, f y ∂Noise.law ι) = _
    simp
  have he (y) : source C G f y = d y := by
    simp [source,f,d,flow,Complex.real_smul,Channels.marks]
  have hd (s) (hs : 0 ≤ s) : HasDerivWithinAt (fun v => mean C G b m c f v x)
      (mean C G b m c d s x) (Ici s) s := by
    have hu := generator C G b m c x hs hf hc (d:=fun _ => 0)
      (fun y => by simp [hF]) (integrable_const 0)
      (fun u _ y => by simp [hF])
    simpa only [he,add_zero] using hu
  have e := integrate (time_test C G b m c x hf hc)
    (time C G b m c x (Complex.continuous_ofReal.comp (flow_cont C G J)) (flow_bound C G J)) hd ht
  have ha : MeasurableSet {y : E | y.1 ∈ J} :=
    measurable_fst (Set.toFinite J).measurableSet
  have hl : (∫ y, flag J y.1 ∂C.kernel G b m c t x) =
      (C.kernel G b m c t x).real {y | y.1 ∈ J} := by
    have eq : (fun y : E => flag J y.1) = {y : E | y.1 ∈ J}.indicator (fun _ => (1:ℝ)) := rfl
    rw [eq,integral_indicator ha,setIntegral_const,smul_eq_mul,mul_one]
  have ez : mean C G b m c f 0 x = f x := by
    rw [mean,C.initial,integral_dirac' _ _ hf.1.stronglyMeasurable]
  rw [ez] at e
  simpa only [mean,f,Function.comp_apply,integral_complex_ofReal,hl,← Complex.ofReal_add,Complex.ofReal_inj] using e

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
