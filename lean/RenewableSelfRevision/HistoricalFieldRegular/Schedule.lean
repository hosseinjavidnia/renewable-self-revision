import RenewableSelfRevision.HistoricalFieldRegular.Profile
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X P : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {f g : Form (P × X) ι}

variable [DecidableEq ι] {i : ι}
variable {J L : Type*} [Fintype J] [Fintype L]
def weight (jac : P × X → ℝ) (rate : J → Form (P × X) ι)
    (logSurv : L → Form (P × X) ι) : Form (P × X) ι :=
  ((fun z => jac z.1) * (∏ j, rate j)) * (fun z => exp ((∑ l, logSurv l) z))

omit [Fintype ι] [FirstCountableTopology X] [MeasurableSpace P] [BorelSpace P] in
theorem smooth_weight {jac : P × X → ℝ} {M : ℝ} (hc : Continuous jac) (hM : ∀ x, |jac x| ≤ M)
    {rate : J → Form (P × X) ι} {logSurv : L → Form (P × X) ι}
    (h : ∀ j, Smooth Bdd i (rate j)) (g : ∀ l, Smooth Bdd i (logSurv l)) :
    Smooth Bdd i (weight jac rate logSurv) :=
  ((Smooth.fixed hc hM).mul (finite_prod _ _ h)).mul (finite_sum _ _ g).exponential

theorem sector {jac : P × X → ℝ} {M : ℝ} (hc : Continuous jac) (hM : ∀ x, |jac x| ≤ M)
    {rate : J → Form (P × X) ι} {logSurv : L → Form (P × X) ι}
    (h : ∀ j, Smooth Bdd i (rate j)) (g : ∀ l, Smooth Bdd i (logSurv l))
    {b v : P × X → ι → ℝ} {B l U : ℝ} (hb : Continuous b) (hv : Continuous v)
    (hB : ∀ x j, |b x j| ≤ B) (hl : 0 < l) (hu : 0 < U)
    (hr : ∀ x j, v x j ∈ Icc l U) :
    Smooth Fast i (avg μ (N b v * weight jac rate logSurv)) :=
  bridge_density μ (smooth_weight hc hM h g) hb hv hB hl hu hr
end RenewableSelfRevision.HistoricalFieldRegular
