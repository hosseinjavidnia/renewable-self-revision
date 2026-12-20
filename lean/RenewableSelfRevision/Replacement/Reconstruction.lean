import RenewableSelfRevision.BoundaryAudit.Calendar
import RenewableSelfRevision.HistoricalDynamics.Alternating

noncomputable section
namespace RenewableSelfRevision.Replacement
open Filter Topology Matrix Predictor Counting HistoricalDynamics.Descendants Real
open scoped Matrix.Norms.Operator Classical

/-- Average the probability of at least one successful change over the
common number of replacements. All later successes stay in the new mode. -/
theorem hidden {r p T : ℝ} (hr : 0 < r) (hp : 0 < p) (ht : 0 < T) :
    HasSum (fun n => poisson (r*T) n * (1-(1-p)^n)) (1-exp (-(r*p*T))) ∧
    0 < 1-exp (-(r*p*T)) := by
  constructor
  · have hh := (poisson_sum (r*T)).sub (poissonPGF (r*T) (1-p))
    rw [show r*T*(1-p-1) = -(r*p*T) by ring] at hh
    exact hh.congr_fun fun n => by ring
  exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))

theorem unidentifiable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : MeasureTheory.Measure Ω) (base : Ω → X)
    (mode : Bool → Ω → Y) (F : X → Y → X) (h : ∀ a b, F a b = a)
    {r p T d : ℝ} (hr : 0 < r) (hp : 0 < p) (ht : 0 < T) (loss : ℝ) (hd : loss = exp (-(d*T))) :
    ¬∃ g : MeasureTheory.Measure X → ℝ,
      g (μ.map fun ω => F (base ω) (mode false ω)) = 0 ∧
      g (μ.map fun ω => F (base ω) (mode true ω)) = loss*(1-exp (-(r*p*T))) := by
  simp only [h,hd]
  rintro ⟨g,ha,hb⟩
  exact (mul_pos (exp_pos _) (hidden hr hp ht).2).ne (ha.symm.trans hb)

variable {S A : Type*} [Fintype S] [Fintype A]
  (Q : Matrix A A ℝ) (B : Matrix A S ℝ) {t : ℝ}

def left (Q : Matrix A A ℝ) : Matrix A S ℝ →L[ℝ] Matrix A S ℝ :=
  (mulLinearMap ℝ Q).toContinuousLinearMap

def right (B : Matrix A S ℝ) : Matrix A A ℝ →L[ℝ] Matrix A S ℝ :=
  ((mulLinearMap ℝ).flip B).toContinuousLinearMap

theorem inverse (ht : 0 ≤ t) (h : IsUnit (-Q).det) :
    upperRight (flow (generator Q B) t) = (-Q)⁻¹ * (1-flow Q t) * B := by
  rw [first_return Q B ht]
  have hc : Continuous (flow Q) := continuous_iff_continuousAt.mpr fun r => (forward Q r).continuousAt
  have hi : IntervalIntegrable (fun s => flow Q s * B) MeasureTheory.volume 0 t :=
    (hc.matrix_mul continuous_const).intervalIntegrable _ _
  have hd (s : ℝ) : HasDerivAt (fun v => (-Q)⁻¹ * (1-flow Q v) * B) (flow Q s * B) s := by
    have hh := (right B).hasFDerivAt.comp_hasDerivAt s
      ((left (S:=A) (-Q)⁻¹).hasFDerivAt.comp_hasDerivAt s ((backward Q s).const_sub 1))
    change HasDerivAt _ ((-Q)⁻¹ * (-(Q * flow Q s)) * B) s at hh
    rw [←neg_mul,Matrix.nonsing_inv_mul_cancel_left _ _ h] at hh
    exact hh
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi
  have he : (1:Matrix A A ℝ) - flow Q 0 = 0 := by
    rw [sub_eq_zero]
    symm
    exact flow_zero (Q:=Q)
  rwa [he,Matrix.mul_zero,Matrix.zero_mul,sub_zero] at hh
end RenewableSelfRevision.Replacement
