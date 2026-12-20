import RenewableSelfRevision.HistoricalBasal.Kernel
import RenewableSelfRevision.HistoricalBasal.Risk

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Windows
open Predictor Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.Operator Classical
variable {S : Type} [Fintype S] {P R Q U : Matrix S S ℝ}
    {a t : ℝ}

/-- n common proposal times. The observable can use the full state
sequence, with arbitrary fixed randomization or time dependence integrated
conditionally on the shared proposal times. -/
def trace (P : Matrix S S ℝ) (f : List S → ℝ) : ℕ → S → List S → ℝ
  | 0,_,w => f w
  | n+1,i,w => ∑ j,P i j * trace P f n j (j::w)

theorem bounded (hp : Subkernel P) (f : List S → ℝ) (hf : ∀ w,f w ∈ Icc (0:ℝ) 1)
    (n : ℕ) (i : S) (w : List S) : trace P f n i w ∈ Icc (0:ℝ) 1 := by
  induction n generalizing i w with
  | zero => exact hf _
  | succ n ih =>
    exact hp.maps (f:=fun j => trace P f n j (j::w)) (fun j => ih _ _) i

theorem finite (hp : Subkernel P) (hr : Subkernel R) (f : List S → ℝ)
    (hf : ∀ w,f w ∈ Icc (0:ℝ) 1) (n : ℕ) (i : S) (w : List S) :
    |trace P f n i w - trace R f n i w| ≤ n * ‖P-R‖ := by
  induction n generalizing i w with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace,trace,← Finset.sum_sub_distrib,Nat.cast_succ,add_mul,one_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j,(P i j*(n * ‖P-R‖) + |(P-R) i j|) := by
        apply Finset.sum_le_sum
        intro j _
        let x := trace P f n j (j::w)
        let y := trace R f n j (j::w)
        have hy : y ∈ Icc (0:ℝ) 1 := bounded hr f hf _ _ _
        change |P i j*x-R i j*y| ≤ _
        rw [show P i j*x-R i j*y=P i j*(x-y)+(P-R) i j*y by rw [Matrix.sub_apply];ring]
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_mul,abs_of_nonneg (hp.nn _ _),abs_of_nonneg hy.1]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (hp.nn _ _))
          (mul_le_of_le_one_right (abs_nonneg _) hy.2)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,←Finset.sum_mul]
        exact add_le_add (mul_le_of_le_one_left (by positivity) (hp.rows _)) (row_norm _ _)

variable {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
def observed (a t : ℝ) (Q : Matrix S S ℝ) (i : S) (μ : Measure Ω)
    (f : Set Ω → ℕ → List S → ℝ) :=
  ∀ E, MeasurableSet E → HasSum (fun n => poisson (a*t) n *
    trace (Step Q a) (f E n) n i []) (μ.real E)

theorem full (ha : 0 < a) (ht : 0 ≤ t) (hq : Subkernel (Step Q a)) (hu : Subkernel (Step U a))
    (i : S) (f : Set Ω → ℕ → List S → ℝ) (hf : ∀ E,MeasurableSet E → ∀ n w,f E n w ∈ Icc (0:ℝ) 1)
    (hm : observed a t Q i μ f) (hn : observed a t U i ν f) :
    Boundary.Distance.tv μ ν ≤ t*‖Q-U‖ := by
  obtain ⟨E,he,h⟩ := (Boundary.Distance.exact_event μ ν).1
  rw [← h]
  have hh : a*t * ‖Step Q a - Step U a‖ = t*‖Q-U‖ := by
    rw [Step,Step,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)]
    field_simp
  rw [← hh]
  apply (abs_le.mp ?_).2
  rw [← Real.norm_eq_abs]
  apply ((hm E he).sub (hn E he)).norm_le_of_bounded ((poisson_mean (a*t)).mul_right _)
  intro n
  have hp := poisson_nn (mul_nonneg ha.le ht) n
  rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (finite hq hu _ (hf E he n) n i []) hp

end RenewableSelfRevision.HistoricalBasal.Windows
