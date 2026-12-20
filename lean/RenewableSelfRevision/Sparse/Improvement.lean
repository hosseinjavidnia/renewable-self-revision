import RenewableSelfRevision.Sparse.Response
import RenewableSelfRevision.Sparse.Readiness

/-! A fair reset during quiet service. A request requires the first
state, and leaves it ready after a success. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Improvement
open Finset Matrix Relation Filter Real Asymptotics
open scoped Classical Topology

def Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1/2
def H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
def μ : Fin 2 → ℝ := fun _ => 1/2

theorem stochastic : Stochastic Q :=
  ⟨fun _ _ => by norm_num [Q],by ext; norm_num [mulVec,dotProduct,Q,Fin.sum_univ_two]⟩

theorem powers (n : ℕ) : Q ^ (n+1) = Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih]
    ext
    norm_num [Matrix.mul_apply,Q,Fin.sum_univ_two]

theorem mixing : Mixing Q μ := by
  refine ⟨1,1/2,by norm_num,by norm_num,by norm_num,fun n i j => ?_⟩
  cases n with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split <;> norm_num [μ]
  | succ n =>
    rw [powers,show Q i j = μ j from rfl,sub_self,abs_zero]
    positivity

theorem isolated_eq : isolated H μ = 1/2 := by
  simp only [isolated,mulVec,dotProduct,Fin.sum_univ_two]
  norm_num [H,μ]

theorem improvement : paired Q H μ 0 = 1/2 ∧ paired Q H μ 0 > isolated H μ ^ 2 := by
  rw [isolated_eq]
  simp only [paired,pow_zero,mulVec,dotProduct,Fin.sum_univ_two]
  norm_num [H,μ]

theorem correction_eq : correction Q H μ = -1/4 := by
  unfold correction
  rw [tsum_eq_single 0,isolated_eq,improvement.1]
  · norm_num
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [paired,powers,isolated_eq]
  simp only [mulVec,dotProduct,Fin.sum_univ_two]
  norm_num [H,μ,Q]

theorem expansion :
    (fun p : ℝ => -log (radius (mix Q H p)) - (p/2-p^2/8)) =O[𝓝 0] (fun p => p^3) := by
  refine (sparse H stochastic mixing).congr' (Eventually.of_forall fun p => ?_) EventuallyEq.rfl
  dsimp only
  rw [prediction,isolated_eq,correction_eq]
  ring

theorem terminal (n : ℕ) : μ ⬝ᵥ (Q ^ n *ᵥ (H *ᵥ 1)) = 1/2 := by
  rw [dotProduct_mulVec,stationary_power mixing.stationary]
  exact isolated_eq

theorem uninterrupted (n : ℕ) : readiness {0} Q μ n = (1/2)^(n+1) := by
  have h : μ ᵥ* projection {0} = Pi.single 0 (1/2) := by
    ext i
    fin_cases i <;> norm_num [projection,vecMul_diagonal,μ,Pi.single_apply]
  have hw (n : ℕ) (i : Fin 2) : ((Q * projection {0}) ^ n *ᵥ 1) i = (1/2)^n := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',←mulVec_mulVec,mulVec,dotProduct,Fin.sum_univ_two,ih,ih,pow_succ]
      simp [projection,mul_diagonal,Q,mul_comm]
  have hh : survival Q μ n = 1 := by rw [survival,(stochastic.power n).2,mixing.total stochastic]
  rw [readiness,h,hh,div_one]
  simp [hw,pow_succ,mul_comm]

end RenewableSelfRevision.Sparse.Improvement
