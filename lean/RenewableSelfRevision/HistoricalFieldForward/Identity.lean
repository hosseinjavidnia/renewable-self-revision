import RenewableSelfRevision.HistoricalFieldForward.Tracks

/-! Exact exponential identity for observed phase changes versus
integrated intensity on the constructed paths. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Recorder
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
open HistoricalFieldPaths
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (HistoricalFieldPaths.Memory (State I X ι))
local notation "M" => C.marks G
local notation "S" => Construction.sys C G b m c
local notation "L" => Switch.run (HistoricalFieldPaths.System.recorded (Construction.sys C G b m c))
variable (hne : ∀ i, C.go i ≠ i)
    (hd : ∀ i, C.ω i = 0)

variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
local notation "μ" => Construction.law C G b m c

def visits (z : Future.Ω E) (t : ℝ) :=
  Counter.count (fun u => (Sample.past t z u).1)
def intensity (z : Future.Ω E) (t : ℝ) := ∫ u in Ioc 0 t, (M).rate (Sample.X z u)

def price (t θ : ℝ) (p : ℝ → E) := ENNReal.ofReal
  (exp (θ * Counter.count (fun u => (p u).1) - (exp θ-1) * Exposure.cost (M).rate t p))

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem price_meas (t θ : ℝ) : Measurable (price C G t θ) := by
  have hm : Measurable (fun p : ℝ → E => fun u => (p u).1) :=
    measurable_pi_iff.mpr fun _ => measurable_fst.comp (measurable_pi_apply _)
  exact ((measurable_const.mul (Counter.meas.comp hm)).sub
    (measurable_const.mul (Exposure.cost_meas _ (C.rate_cont G) t))).exp.ennreal_ofReal

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem terminal (t θ : ℝ) (z : H) (hz : ok z) (ht : z.1.1 = t) :
    price C G t θ (Sample.saved t z.2) = Tilt.weight θ N (A C G b m c) z := by
  have he : z.2.1.1 = t := hz.1.trans ht
  have ht' : 0 ≤ t := hz.2.1.trans_eq ht
  have h (u) : (Sample.saved t z.2 u).1 = view z.2 u := by
    rcases le_total u t with hu|hu
    · simp [Sample.saved,Sample.cutoff,min_eq_left hu,view,max_comm]
    simp [Sample.saved,Sample.cutoff,min_eq_right hu,view,max_eq_left (ht'.trans hu),
      max_eq_right ht',Tape.read,he,not_lt.mpr hu]
  have hc : Exposure.cost (M).rate t (Sample.saved t z.2) = A C G b m c z := by
    refine (Exposure.agree _ (C.rate_cont G) (Tape.read z.2)
      (fun u _ => Tape.right z.2 u) t).trans ?_
    unfold A Charge.cost
    rw [he]
    rfl
  unfold price Tilt.weight N
  rw [hc,funext h]

include hne hd in
omit [TopologicalSpace.PseudoMetrizableSpace X] in
theorem one (x : E) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) (w : ι → Path) :
    (∫⁻ y, price C G t θ (Sample.saved t y)
        ∂(S).recorded.conditional t (w,Tape.blank x)) = 1 := by
  let z : H := ((0,w),Tape.blank x)
  have he : view z.2 = fun _ => x.1 := by
    funext u; simp [view,z,Tape.blank,Tape.read,Tape.tape]
  have h₀ : ok z := ⟨rfl,le_rfl,0,by rw [he];exact Counter.constant _⟩
  have hf : Measurable (fun y => price C G t θ (Sample.saved t y)) :=
    (price_meas C G t θ).comp (Sample.saved_meas t)
  rw [Switch.conditional_test _ _ _ _ hf]
  refine Eq.trans (Tilt.total L θ (tracks C G b m c hne hd) (hf.comp measurable_snd)
    t (terminal C G b m c t θ) z h₀ ht) ?_
  have hz : N z = 0 := by
    rw [N,he,Counter.value (Counter.constant x.1),Nat.cast_zero]
  have ha : A C G b m c z = 0 := by simp [A,Charge.cost,z,Tape.blank]
  simp [Tilt.weight,hz,ha]

include hne hd in
omit [TopologicalSpace.PseudoMetrizableSpace X] in
theorem identity (x : E) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    (∫⁻ z, ENNReal.ofReal (exp (θ*visits z t - (exp θ-1)*intensity C G z t)) ∂μ x) = 1 := by
  have hf := price_meas C G t θ
  refine Eq.trans ?_ (((S).history _ (Construction.join C G b m c) x ht hf).trans ?_)
  · refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold price intensity visits Sample.past
    dsimp only
    rw [Exposure.agree _ (C.rate_cont G) (Sample.X z) (Sample.right z)]
  have he : Measurable (fun y => price C G t θ (Sample.saved t y)) :=
    hf.comp (Sample.saved_meas t)
  rw [Switch.P_test _ _ _ _ he]
  simp_rw [one C G b m c hne hd x ht θ]
  simp

end Recorder

end RenewableSelfRevision.HistoricalFieldForward
