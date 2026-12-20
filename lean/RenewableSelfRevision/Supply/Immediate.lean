import RenewableSelfRevision.Supply.Endpoints

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology Set
open scoped Classical
variable {b u q v l d : ℝ} {M k : ℕ} {L : ℕ → ℝ}

def strictPay (b u q : ℝ) (M : ℕ) : ℕ → Bin M → (ℕ → ℝ) → ℝ
  | 0,_,L => L 0
  | n+1,i,L => ∑ j : Bin M, ∑ a, if deliver (M+1) i.succ a=j.succ then
      turn b u q 1 (i.val+1) a *
        strictPay b u q M n j (fun k => L (take (i.val+1) a + k)) else 0

theorem turn_nn_closed (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (i : ℕ) (a : Flag) : 0 ≤ turn b u q v i a :=
  mul_nonneg (flag_nn hu.1 hu.2 hq.1 hq.2 _) (mul_nonneg (pow_nonneg hb _) (pow_nonneg hv _))

theorem strict_compare (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (n : ℕ) (i : Bin M) {L L' : ℕ → ℝ} (h : ∀ j ≤ n, L j ≤ L' j) :
    strictPay b u q M n i L ≤ strictPay b u q M n i L' := by
  induction n generalizing L L' i with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [strictPay,strictPay]
    refine sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
    split
    · exact mul_le_mul_of_nonneg_left (ih j fun k hk => h _ (by have := take_le (i.val+1) a; omega))
        (turn_nn_closed hb hu hq one_pos.le _ _)
    exact le_rfl

theorem strict_scalar (b u q v : ℝ) (M n : ℕ) (i : Bin M) (C : ℝ) :
    strictPay b u q M n i (fun j => C*v^j) = C * ((hard b u q v M)^n *ᵥ 1) i := by
  induction n generalizing C i with
  | zero => simp [strictPay]
  | succ n ih =>
    rw [strictPay,pow_succ',←mulVec_mulVec,mulVec,dotProduct,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show hard b u q v M i j = ∑ a, if deliver (M+1) i.succ a=j.succ then turn b u q v (i.val+1) a else 0 by rfl,sum_mul,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    split
    · simp only [pow_add,←mul_assoc]
      rw [ih]
      simp only [turn,one_pow]
      ring
    simp

theorem strict_power (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (hL : powerBounds L v k) (M : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (i : Bin M) (n : ℕ),
      c * rho (hard b u q v M)^n ≤ strictPay b u q M n i L ∧
        strictPay b u q M n i L ≤ C*(1+(n:ℝ))^k*rho (hard b u q v M)^n := by
  obtain ⟨a,A,ha,hA,hh⟩ := hL
  obtain ⟨c,C,hc,hC,h⟩ := irreducible_power (hard_nn hb hu hq hv M) (hard_reach hb hu hq hv)
  refine ⟨a*c,A*C,mul_pos ha hc,mul_pos hA hC,fun i n => ?_⟩
  have he : a*((hard b u q v M)^n *ᵥ 1) i ≤ strictPay b u q M n i L := by
    rw [←strict_scalar]
    apply strict_compare hb.le (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hq)
    exact fun j _ => (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right ha.le (one_le_pow₀ (by simp))) (pow_pos hv _).le).trans (hh _).1
  have hh' : strictPay b u q M n i L ≤ A*(1+(n:ℝ))^k*((hard b u q v M)^n *ᵥ 1) i := by
    rw [←strict_scalar]
    apply strict_compare hb.le (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hq)
    intro j hj
    exact (hh j).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_left hj 1) _) hA.le) (pow_pos hv _).le)
  exact ⟨(mul_assoc ..).le.trans ((mul_le_mul_of_nonneg_left (h i n).1 ha.le).trans he),
    hh'.trans ((mul_le_mul_of_nonneg_left (h i n).2 (by positivity)).trans_eq (by ring))⟩

end RenewableSelfRevision.Supply
