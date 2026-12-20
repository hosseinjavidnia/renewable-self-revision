import RenewableSelfRevision.HistoricalDynamics.Phase
import RenewableSelfRevision.HistoricalDynamics.Delay
import RenewableSelfRevision.Counting.Launch
import RenewableSelfRevision.HistoricalInformation.Innovation

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal
open Predictor HistoricalDynamics Filter Topology MeasureTheory Real
open scoped Matrix Matrix.Norms.Operator Classical
variable {S : Type} [Fintype S] [Nonempty S] {Q : Matrix S S ℝ} {a s t : ℝ}

omit [Nonempty S] in
theorem shift (Q : Matrix S S ℝ) (s t : ℝ) :
    flow (Q-s • (1:Matrix S S ℝ)) t = discount s t • flow Q t := by
  have he : t • (Q-s • (1:Matrix S S ℝ)) =
      (-s*t) • (1:Matrix S S ℝ) + t • Q := by
    rw [smul_sub,smul_smul,neg_mul,mul_comm s t,neg_smul];abel
  rw [flow,he,←Algebra.algebraMap_eq_smul_one,
    Matrix.exp_add_of_commute ℝ (algebraMap ℝ (Matrix S S ℝ) (-s*t)) (t • Q)
      (by exact Algebra.commutes _ _),←NormedSpace.algebraMap_exp_comm,←Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  rfl

theorem laplace (hq : Killed Q) (hs : 0 < s) :
    IsUnit (s • (1:Matrix S S ℝ)-Q).det ∧
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..(n:ℝ), discount s t • flow Q t)
      atTop (𝓝 ((s • (1:Matrix S S ℝ)-Q)⁻¹)) := by
  have hh : ‖flow (Q-s • (1:Matrix S S ℝ)) 1‖ < 1 := by
    rw [shift,discount,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (exp_pos _).le (hq.subkernel zero_le_one).norm).trans_lt
      (exp_lt_one_iff.mpr (by linarith))
  have hl := phaseLimits _ one_pos hh
  have hi := regular _ hh
  rw [neg_sub] at hi
  refine ⟨hi,?_⟩
  simpa only [dwell,mul_one,neg_sub,shift] using hl.1

theorem first_moments (r : S → ℝ) (i : S) (ht : 0 < t) (h : ‖flow Q t‖ < 1) :
    Tendsto (fun n : ℕ => (dwell Q (n*t) *ᵥ r) i) atTop (𝓝 (((-Q)⁻¹ *ᵥ r) i)) ∧
    Tendsto (fun n : ℕ => (moment Q (n*t) *ᵥ r) i) atTop (𝓝 (((-Q)⁻¹^2 *ᵥ r) i)) := by
  have he : Continuous (fun M : Matrix S S ℝ => (M *ᵥ r) i) := by
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  have hv := phaseLimits Q ht h
  exact ⟨(he.tendsto _).comp hv.1,(he.tendsto _).comp hv.2⟩

omit [Nonempty S] in
theorem propagation {A : Type*} [Fintype A] (B : Matrix S A ℝ) (ht : 0 ≤ t) :
    Counting.upperRight (flow (Counting.generator Q B) t) =
       ∫ s in (0:ℝ)..t, flow Q s * B := Counting.first_return _ _ ht

theorem transform (hq : Killed Q) (hs : 0 < s) (r : S → ℝ) (i : S) :
    Tendsto (fun n : ℕ => ((∫ t in (0:ℝ)..(n:ℝ), discount s t • flow Q t) *ᵥ r) i)
      atTop (𝓝 (((s • (1:Matrix S S ℝ)-Q)⁻¹ *ᵥ r) i)) := by
  have he : Continuous (fun M : Matrix S S ℝ => (M *ᵥ r) i) := by
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  exact (he.tendsto _).comp (laplace hq hs).2

omit [Nonempty S] in
theorem founding_limit (r : S → ℝ) (i : S) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hn : ∀ᵐ t ∂ν, 0 ≤ t)
    (h : ∀ s > 0, (∫ t,discount s t ∂ν) = ((s • (1:Matrix S S ℝ)-Q)⁻¹ *ᵥ r) i) :
    Tendsto (fun s : ℝ => ((s • (1:Matrix S S ℝ)-Q)⁻¹ *ᵥ r) i)
      (𝓝[>] 0) (𝓝 (ν.real Set.univ)) :=
  (laplaceMass hn).congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using h s hs)

end RenewableSelfRevision.HistoricalBasal
