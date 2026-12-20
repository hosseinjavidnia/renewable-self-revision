import RenewableSelfRevision.HistoricalFieldForward.Small

/-! The exact jump contribution on terminal physical tests with the original
two competing intensities. -/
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

def source (f : E → ℂ) (x : E) :=
  (M).h x • (f ((M).progress x)-f x) + (M).d x • (f ((M).death x)-f x)

def eval (f : E → ℂ) (t : ℝ) (z : H) :=
  Hold.eval L (fun v => f v.2) t z

def changeAlong (f : E → ℂ) (x : H) (t : ℝ) (s : ℝ) :=
  let z := (L).advance x s
  let val (y) := eval C G b m c f t (z.1,y) - f ((L).advance x t).2
  (L).R x s • ((M).h z.2 • val ((M).progress z.2) + (M).d z.2 • val ((M).death z.2))

omit [TopologicalSpace I] [BorelSpace I] [DiscreteTopology I] [Fintype I] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X] [Fintype ι] in
theorem lift_test {f : E → ℂ} (hf : Test f) : Test (fun z : H => f z.2) :=
  ⟨hf.1.comp measurable_snd,fun _ => hf.2 _⟩

theorem integral (x : H) (t : ℝ) {f : E → ℂ} (hf : Test f) :
    eval C G b m c f t x - f ((L).advance x t).2 =
      ∫ s in Ioc ((L).now x) t, changeAlong C G b m c f x t s := by
  let F (z : H) := eval C G b m c f t z - f ((L).advance x t).2
  have he : Test (eval C G b m c f t) := (lift_test hf).apply ((L).total t)
  have hm : Measurable F := he.1.sub measurable_const
  haveI := Hold.finite_first L t x
  have hi : Integrable F ((L).first t x) :=
    (he.int _).sub (integrable_const _)
  refine Eq.trans (Hold.difference L _ _ (lift_test hf)) ?_
  refine Eq.trans (Hold.first_integral L _ _ hi) ?_
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  let z := (L).advance x s
  have h : Measurable (fun y : E => F (z.1,y)) := hm.comp (measurable_const.prodMk measurable_id)
  change ((L).R x s * (L).intensity x s) • (∫ y, F y ∂(L).mark z) = _
  rw [Jump.lift S _ hm,mul_smul]
  exact congrArg ((L).R x s • ·) (Jump.mark M z.2 h)

theorem bound (x : H) (t s : ℝ) {f : E → ℂ} (hf : Test f) :
    ‖changeAlong C G b m c f x t s‖ ≤ 2*(M).B := by
  let z := (L).advance x s
  let val (y : E) := eval C G b m c f t (z.1,y) - f ((L).advance x t).2
  have hv (y : E) : ‖val y‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add ((lift_test hf).norm _) (hf.2 _)).trans (by norm_num))
  have hr : (L).R x s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (integral_nonneg (fun _ => ((L).bound _).1)))
  change ‖(L).R x s • ((M).h z.2 • val ((M).progress z.2) + (M).d z.2 • val ((M).death z.2))‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < (L).R x s from exp_pos _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hr).trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ((M).pos _),
    abs_of_nonneg ((M).nonneg _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hv _) ((M).pos _))
    (mul_le_mul_of_nonneg_left (hv _) ((M).nonneg _))).trans ?_
  linarith [(M).bound z.2]

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
