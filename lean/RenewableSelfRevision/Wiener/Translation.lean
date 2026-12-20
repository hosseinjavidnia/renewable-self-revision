import RenewableSelfRevision.Wiener.Window
import RenewableSelfRevision.Wiener.Transforms

/-! Quadratic expansion and deterministic translation on a finite partition. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory Finset
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ι → ℝ) →L[ℝ] E)

/-- Image of the coefficient vector. No inverse covariance is used. -/
def drift (g : E →L[ℝ] ℝ) := L (fun i => g (L (Pi.single i (1:ℝ))))

theorem drift_eval (g a : E →L[ℝ] ℝ) :
    a (drift L g) = ∑ i, g (L (Pi.single i 1)) * a (L (Pi.single i 1)) := by
  let c (i : ι) := g (L (Pi.single i 1))
  have e : (∑ i, c i • (Pi.single i 1 : ι → ℝ)) = c := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
  change a (L c) = ∑ i, c i * a (L (Pi.single i 1))
  calc
    _ = a (L (∑ i, c i • (Pi.single i 1 : ι → ℝ))) := by rw [e]
    _ = _ := by simp [map_sum]

theorem energy_add (g a : E →L[ℝ] ℝ) (u : ℝ) :
    (energy L (g + u • a) : ℝ) =
      energy L g + 2*u*a (drift L g) + u^2*(energy L a:ℝ) := by
  simp only [energy_real,drift_eval,mul_sum,← sum_add_distrib,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

def shift (m : E) (w : C(ℝ≥0,E)) := w + line m

@[simp] theorem shift_zero (m : E) (w : C(ℝ≥0,E)) : shift m w 0 = w 0 := by
  simp [shift,line]

def testDrift (t : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → E →L[ℝ] ℝ) (m : E) :=
  ∑ k ∈ range n, (dt t k:ℝ) * a k m

theorem testSum_shift {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ)
    (a : ℕ → E →L[ℝ] ℝ) (m : E) (w : C(ℝ≥0,E)) :
    testSum t n a (shift m w) = testSum t n a w + testDrift t n a m := by
  unfold testSum testDrift
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [shift,line,ContinuousMap.add_apply,ContinuousMap.coe_mk,dt,
    NNReal.coe_sub (ht (Nat.le_succ k)),map_add,map_sub,map_smul,smul_eq_mul]
  ring

theorem testSum_add {t : ℕ → ℝ≥0} (h0 : t 0 = 0) (n : ℕ)
    (g : E →L[ℝ] ℝ) (a : ℕ → E →L[ℝ] ℝ) (u : ℝ) (w : C(ℝ≥0,E)) (hw : w 0 = 0) :
    testSum t n (fun k => g + u • a k) w = g (w (t n)) + u * testSum t n a w := by
  simp only [testSum,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,sum_add_distrib,← mul_sum]
  simp only [map_sub]
  rw [sum_range_sub (fun k => g (w (t k))),h0,hw,map_zero,sub_zero]

theorem testVar_add {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : t 0 = 0) (n : ℕ)
    (g : E →L[ℝ] ℝ) (a : ℕ → E →L[ℝ] ℝ) (u : ℝ) :
    (testVar L t n (fun k => g + u • a k):ℝ) =
      (t n:ℝ)*(energy L g:ℝ) + 2*u*testDrift t n a (drift L g) +
      u^2*(testVar L t n a:ℝ) := by
  have e : ∑ k ∈ range n, (dt t k:ℝ) = t n := by
    simp only [dt,NNReal.coe_sub (ht (Nat.le_succ _))]
    rw [sum_range_sub (fun k => (t k:ℝ)), h0, NNReal.coe_zero,sub_zero]
  simp only [testVar,NNReal.coe_sum, NNReal.coe_mul,energy_add,testDrift,← e,
    sum_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem testSum_dual (t : ℕ → ℝ≥0) {n : ℕ} (f : StrongDual ℝ (Fin n → E)) :
    ∃ a : ℕ → E →L[ℝ] ℝ, testSum t n a = f ∘ deltas t n := by
  let a (k : ℕ) := if h : k < n then
    f.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => E) ⟨k,h⟩) else 0
  refine ⟨a,?_⟩
  funext w
  rw [testSum,← Fin.sum_univ_eq_sum_range]
  simp only [a,dif_pos (Fin.isLt _),Fin.eta,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply,← map_sum]
  exact congrArg f (univ_sum_single (deltas t n w))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
@[fun_prop] theorem shift_measurable (m : E) : Measurable (shift m) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ => (eval_measurable _).add measurable_const

@[fun_prop] theorem testSum_measurable (t : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → E →L[ℝ] ℝ) :
    Measurable (testSum t n a) :=
  Finset.measurable_sum _ fun k _ => (a k).continuous.measurable.comp
    ((eval_measurable _).sub (eval_measurable _))

end RenewableSelfRevision.Wiener
