import RenewableSelfRevision.Boundary.Tree
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

/-! Every command has a jointly mass-preserving receipt partition,
including a missing receipt. The updated state retains physical costs,
even on a path whose service flag has already fallen to zero. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

structure Experiment (A O S : Type*) [Fintype O] [MeasurableSpace S] where
  menu : History A O → Menu A
  joint : History A O → A → O → Kernel S S
  total : ∀ H a x, ∑ o, joint H a o x Set.univ = 1

namespace Experiment
variable {A O S : Type*} [Fintype O] [MeasurableSpace S]
    (E : Experiment A O S) {n : ℕ}

def update (H : History A O) (a : A) (o : O) (μ : Measure S) := μ.bind (E.joint H a o)

def objective (W : S → ℝ) : Plant A O (Measure S) :=
  ⟨E.menu,E.update,fun _ μ => ∫ x, W x ∂μ⟩

def stopped : {n : ℕ} → Tree A O n → History A O → Measure S → Measure S
  | _, .stop, _, μ => μ
  | _, .issue a t, H, μ => ∑ o, stopped (t o) ((a,o)::H) (E.update H a o μ)

theorem partition (H : History A O) (a : A) (μ : Measure S) :
    ∑ o, E.update H a o μ Set.univ = μ Set.univ := by
  simp only [update,Measure.bind_apply MeasurableSet.univ (Kernel.measurable _).aemeasurable]
  rw [←lintegral_finset_sum _ (fun o _ => (E.joint H a o).measurable_coe MeasurableSet.univ)]
  simp only [E.total,lintegral_const,one_mul]

theorem total_mass (t : Tree A O n) (H : History A O) (μ : Measure S) :
    E.stopped t H μ Set.univ = μ Set.univ := by
  induction t generalizing H μ with
  | stop => rfl
  | issue a t ih => simp only [stopped,Measure.finset_sum_apply,ih,partition]

theorem evaluate (W : S → ℝ) (t : Tree A O n) (H : History A O) (μ : Measure S)
    (hi : Integrable W (E.stopped t H μ)) :
    (E.objective W).evaluate t H μ = ∫ x, W x ∂E.stopped t H μ := by
  induction t generalizing H μ with
  | stop => rfl
  | issue a t ih =>
    rw [stopped] at hi ⊢
    have hu (o : O) (ho : o ∈ univ) :
        Integrable W (E.stopped (t o) ((a,o)::H) (E.update H a o μ)) := by
      apply hi.mono_measure
      apply Measure.le_iff.mpr
      intro U _
      rw [Measure.finset_sum_apply]
      exact single_le_sum (f:=fun i => E.stopped (t i) ((a,i)::H) (E.update H a i μ) U)
        (fun _ _ => bot_le) ho
    rw [Plant.evaluate,integral_finset_sum_measure hu]
    exact sum_congr rfl fun o ho => ih o _ _ (hu _ ho)

theorem bounded (W : S → ℝ) (hm : Measurable W) {C : ℝ} (hb : ∀ x, ‖W x‖ ≤ C)
    (t : Tree A O n) (H : History A O) (μ : Measure S) [IsFiniteMeasure μ] :
    (E.objective W).evaluate t H μ = ∫ x, W x ∂E.stopped t H μ := by
  haveI : IsFiniteMeasure (E.stopped t H μ) := ⟨by rw [total_mass]; exact measure_lt_top _ _⟩
  exact E.evaluate W t H μ (Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall hb))

theorem reliability (F : Set S) (hf : MeasurableSet F) (t : Tree A O n) (H : History A O)
    (μ : Measure S) [IsFiniteMeasure μ] :
    (E.objective (F.indicator (fun _ => 1))).evaluate t H μ = (E.stopped t H μ).real F := by
  have hh (x : S) : ‖F.indicator (fun _ => (1:ℝ)) x‖ ≤ 1 := by
    unfold Set.indicator
    split <;> simp
  rw [E.bounded _ (measurable_const.indicator hf) hh,integral_indicator hf,setIntegral_const,
    smul_eq_mul,mul_one]

theorem consistency (W : S → ℝ) (t : Tree A O n) (H : History A O)
    (μ : Measure S) (hi : Integrable W (E.stopped t H μ)) (F : Set S)
    (hf : MeasurableSet F) (hc : ∀ x ∈ F, W x = 0) :
    (E.objective W).evaluate t H μ = ∫ x in Fᶜ, W x ∂E.stopped t H μ := by
  rw [E.evaluate _ _ _ _ hi,←integral_indicator hf.compl]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases h : x ∈ F
    · simp [Set.indicator,h,hc _ h]
    simp [Set.indicator,h]

theorem optimize (W : S → ℝ) (hm : Measurable W) {C : ℝ} (hb : ∀ x, ‖W x‖ ≤ C)
    (n : ℕ) (H : History A O) (μ : Measure S) [IsFiniteMeasure μ] :
    IsGreatest {v | ∃ t : Tree A O n, (E.objective W).legal t H ∧
        (∫ x, W x ∂E.stopped t H μ) = v} ((E.objective W).relaxed n H μ) := by
  simp_rw [←E.bounded W hm hb]
  exact (E.objective W).value _ _ _

end Experiment

def weighted {I S : Type*} [Fintype I] (F : Set S) (θ : I → ℝ) (g : S → I → ℝ)
    (z : ℝ) (Q : S → ℕ) (h : S → ℝ) :=
  F.indicator (fun x => Real.exp (∑ i, θ i * g x i) * z ^ Q x * h x)

theorem weighted_nonneg {I S : Type*} [Fintype I] (F : Set S) (θ : I → ℝ)
    (g : S → I → ℝ) {z : ℝ} (hz : 0 < z) (Q : S → ℕ) {h : S → ℝ}
    (hh : ∀ x, 0 < h x) (x : S) : 0 ≤ weighted F θ g z Q h x := by
  have := hh x
  unfold weighted Set.indicator
  split <;> positivity

end RenewableSelfRevision.Boundary
