import RenewableSelfRevision.Markov.Partition
import RenewableSelfRevision.Wiener.Transforms

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Filter Topology MeasureTheory InnerProductSpace
open scoped NNReal InnerProductSpace Classical

variable {S A E : Type*} [Fintype S] [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) (o : S) (M : S → A → E)

def vector (ia : S × A) : E :=
  Real.sqrt (Q.weight o ia.1 * Q.p ia.1 ia.2) • M ia.1 ia.2

def driver : (S × A → ℝ) →L[ℝ] E :=
  ∑ ia, (ContinuousLinearMap.proj ia : (S × A → ℝ) →L[ℝ] ℝ).smulRight (Q.vector o M ia)

theorem driver_single (ia : S × A) : Q.driver o M (Pi.single ia 1) = Q.vector o M ia := by
  simp [driver,ContinuousLinearMap.sum_apply,Pi.single_apply]

def dir [CompleteSpace E] (g : E →L[ℝ] ℝ) : E := (toDual ℝ E).symm g

theorem dir_eval [CompleteSpace E] (g : E →L[ℝ] ℝ) (x : E) :
    ⟪x,dir g⟫_ℝ = g x := by rw [real_inner_comm]; exact toDual_symm_apply

theorem driver_energy [CompleteSpace E] (g : E →L[ℝ] ℝ) :
    (Wiener.energy (Q.driver o M) g:ℝ) = ⟪Q.scatter o M (dir g),dir g⟫_ℝ := by
  rw [Wiener.energy_real,scatter_diag,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [driver_single,vector,dir_eval,map_smul,smul_eq_mul,mul_pow,Real.sq_sqrt]
  · exact mul_assoc _ _ _
  · exact mul_nonneg (Q.weight_pos o _).le (Q.nn _ _)

variable [CompleteSpace E] {t : ℕ → ℝ≥0}

theorem partition_exponent (ht : Monotone t) (g : ℕ → E →L[ℝ] ℝ) (n : ℕ) :
    Q.exponent o M (chunks t (fun k => dir (g k)) n) =
    -(Wiener.testVar (Q.driver o M) t n g : ℝ) / 2 := by
  induction n with
  | zero => simp [exponent,chunks,Wiener.testVar]
  | succ n ih =>
    simp only [exponent,chunks,Wiener.testVar] at *
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,ih,
        sum_range_succ,NNReal.coe_add,NNReal.coe_mul,driver_energy,Wiener.dt,
        NNReal.coe_sub (ht (Nat.le_succ n))]
    simp only [List.map_singleton,List.sum_singleton,chunk]
    ring

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem sampled_limit (hm : ∀ i, Q.row M i = 0) (ht : Monotone t)
    (g : ℕ → E →L[ℝ] ℝ) (n : ℕ) (i : S) :
    let w := chunks t (fun k => dir (g k)) n
    Tendsto (fun B : ℝ => Q.expect (steps B w) i
        (fun v => phase B⁻¹ (Q.score M B w i v))) atTop
      (𝓝 (∫ p, Complex.exp ((Wiener.testSum t n g p:ℂ)*Complex.I)
        ∂Wiener.law (Q.driver o M))) := by
  have h := Q.finite_blocks M o hm (t := fun B : ℝ => B⁻¹)
    (tendsto_inv_atTop_nhdsGT_zero) _ (chunk_limit ht (fun k => dir (g k)) n) i
  have he := Wiener.partition_char (Q.driver o M) ht n g 1
  simp only [Complex.ofReal_one,one_mul,one_pow,mul_one] at he
  rw [partition_exponent Q o M ht] at h
  dsimp only
  rw [he]
  simpa only [Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat] using h

end RenewableSelfRevision.Markov.Law
