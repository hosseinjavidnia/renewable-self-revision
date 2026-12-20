import RenewableSelfRevision.Sparse.Response

/-! A request restarts a random finite recovery countdown. Countdown
zero means the device is ready now, with no delay before the next test. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Recovery
open Finset Matrix Relation Filter Real Asymptotics
open scoped Classical Topology
variable {d : ℕ}

abbrev State (d : ℕ) := Fin (d+1)
def after (n : ℕ) (i : State d) : State d := ⟨i.val - n,by omega⟩
def quiet (d : ℕ) : Matrix (State d) (State d) ℝ :=
  Matrix.of fun i j => if after 1 i = j then 1 else 0
def request (ν : State d → ℝ) : Matrix (State d) (State d) ℝ :=
  Matrix.of fun i j => if i = 0 then ν j else 0
def ready (d : ℕ) : State d → ℝ := Pi.single 0 1

theorem action (x : State d → ℝ) (i : State d) : (quiet d *ᵥ x) i = x (after 1 i) := by
  simp [mulVec,dotProduct,quiet,ite_mul]

theorem powers (n : ℕ) (i j : State d) :
    (quiet d ^ n) i j = if after n i = j then 1 else 0 := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    have h : after 0 i = i := by ext; simp [after]
    rw [h]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    have h : after n (after 1 i) = after (n+1) i := by
      ext
      simp only [after]
      omega
    trans (quiet d ^ n) (after 1 i) j
    · simp [quiet,ite_mul]
    rw [ih,h]

theorem vector (n : ℕ) (x : State d → ℝ) (i : State d) :
    (quiet d ^ n *ᵥ x) i = x (after n i) := by
  simp [mulVec,dotProduct,powers,ite_mul]

theorem stochastic (d : ℕ) : Stochastic (quiet d) := by
  refine ⟨fun i j => ?_,funext fun i => action 1 i⟩
  rw [quiet,Matrix.of_apply]
  split <;> simp

theorem ready_eq (j : State d) : ready d j = if (0 : State d) = j then 1 else 0 := by
  simp [ready,Pi.single_apply,eq_comm]

theorem after_zero (n : ℕ) (i : State d) : after n i = 0 ↔ i.val ≤ n := by
  rw [Fin.ext_iff]
  simp [after,Nat.sub_eq_zero_iff_le]

theorem mixing (d : ℕ) : Mixing (quiet d) (ready d) := by
  refine ⟨2^d,1/2,by positivity,by norm_num,by norm_num,fun n i j => ?_⟩
  rw [powers,ready_eq]
  by_cases hn : d ≤ n
  · rw [(after_zero _ _).mpr (show i.val ≤ n by omega),sub_self,abs_zero]
    positivity
  have hh : (1:ℝ) ≤ 2^d * (1/2)^n := by
    rw [one_div,inv_pow,←div_eq_mul_inv,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  split <;> split <;> norm_num <;> linarith

variable (ν : State d → ℝ)

theorem requested (x : State d → ℝ) (i : State d) :
    (request ν *ᵥ x) i = if i = 0 then ν ⬝ᵥ x else 0 := by
  by_cases hi : i = 0 <;> simp [mulVec,dotProduct,request,hi]

theorem probe (x : State d → ℝ) : ready d ⬝ᵥ (request ν *ᵥ x) = ν ⬝ᵥ x := by
  simp [ready,requested]

theorem one (ht : ∑ j, ν j = 1) : isolated (request ν) (ready d) = 1 := by
  rw [isolated,probe]
  simpa [dotProduct] using ht

theorem two (ht : ∑ j, ν j = 1) (k : ℕ) : paired (quiet d) (request ν) (ready d) k =
    ∑ i, if i.val ≤ k then ν i else 0 := by
  rw [paired,probe,dotProduct]
  simp [vector,requested,after_zero,mul_ite,dotProduct,ht]

theorem expectation (ht : ∑ j, ν j = 1) :
    correction (quiet d) (request ν) (ready d) = ∑ i, ν i * i.val := by
  have h (k : ℕ) : isolated (request ν) (ready d) ^ 2 -
      paired (quiet d) (request ν) (ready d) k = ∑ i, if k < i.val then ν i else 0 := by
    rw [one ν ht,one_pow,two ν ht,←ht,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i.val ≤ k <;> simp [h,not_lt.mpr,lt_of_not_ge]
  simp only [correction,h]
  rw [tsum_eq_sum (s:=range d)]
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_filter,show (range d).filter (fun k => k < i.val) = range i.val by
      ext k; simp only [mem_filter,mem_range]; omega]
    simp [mul_comm]
  intro k hk
  rw [mem_range] at hk
  exact sum_eq_zero fun i _ => if_neg (by omega)

theorem expansion (ht : ∑ j, ν j = 1) :
    (fun p : ℝ => -log (radius (mix (quiet d) (request ν) p)) -
      (∑ i, ν i * i.val)*p^2) =O[𝓝 0] (fun p => p^3) := by
  simpa [prediction,one ν ht,expectation ν ht] using sparse (request ν) (stochastic d) (mixing d)

end RenewableSelfRevision.Sparse.Recovery
