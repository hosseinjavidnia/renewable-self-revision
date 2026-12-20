import RenewableSelfRevision.Supply.Sufficient
import RenewableSelfRevision.Supply.ResetBlock

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  {K : Matrix S S ℝ} {E : Matrix S T ℝ} {J : Matrix T T ℝ} {b : ℝ}

def continued (K : Matrix S S ℝ) (E : Matrix S T ℝ) (J : Matrix T T ℝ) : ℕ → S → ℝ
  | 0 => 1
  | n+1 => K *ᵥ continued K E J n + E *ᵥ (J^n *ᵥ 1)

theorem split_exit (K : Matrix S S ℝ) (E : Matrix S T ℝ) (J : Matrix T T ℝ) (n : ℕ) :
    continued K E J n = K^n *ᵥ 1 + ∑ j ∈ range n, K^(n-1-j) *ᵥ (E *ᵥ (J^j *ᵥ 1)) := by
  induction n with
  | zero => simp [continued]
  | succ n ih =>
    rw [continued,ih,mulVec_add,mulVec_sum,sum_range_succ,pow_succ',←mulVec_mulVec]
    have he : (∑ j ∈ range n, K *ᵥ (K^(n-1-j) *ᵥ (E *ᵥ (J^j *ᵥ 1)))) =
        ∑ j ∈ range n, K^(n+1-1-j) *ᵥ (E *ᵥ (J^j *ᵥ 1)) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [mulVec_mulVec,←pow_succ',show n-1-j+1=n+1-1-j by omega]
    rw [he]
    simp [add_assoc]

theorem service_bounds (nn : NN K) (hn : positive E) (hj : NN J)
    (hb : 0 ≤ b) (hd : J *ᵥ 1 ≤ b • (1:T → ℝ)) (he : E *ᵥ 1 ≤ 1) {ν : S → ℝ}
    (hu : 0 ≤ ν) (n : ℕ) :
    survival K ν n ≤ ν ⬝ᵥ continued K E J n ∧
      ν ⬝ᵥ continued K E J n ≤ survival K ν n + exits b (survival K ν) n := by
  rw [split_exit,dotProduct_add,dotProduct_sum]
  have h0 : (0:T → ℝ) ≤ 1 := fun _ => zero_le_one
  refine ⟨le_add_of_nonneg_right ?_,add_le_add le_rfl ?_⟩
  · exact sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg (hu i)
      (positive.vec (pow_nn nn _) (hn.vec (positive.vec (pow_nn hj _) h0)) i)
  apply sum_le_sum
  intro j _
  have hs : J^j *ᵥ 1 ≤ b^j • (1:T → ℝ) := fun i => super_power (u:=1) (v:=1) hj hb (fun j _ => hd j) j (full _ i)
  have hh := hn.compare hs
  rw [mulVec_smul] at hh
  have ht := monotone_vec (pow_nn nn (n-1-j)) (hh.trans
    (show b^j • (E *ᵥ 1) ≤ b^j • 1 from fun i => mul_le_mul_of_nonneg_left (he i) (pow_nonneg hb _)))
  rw [mulVec_smul] at ht
  rw [mul_comm,survival,←smul_eq_mul,←dotProduct_smul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hu i)

omit [Fintype S] [DecidableEq S] in
theorem disabled_column (E : Matrix S T ℝ) (J : Matrix T T ℝ) {a : T → ℝ}
    (ha : ∀ i j, J i j = if i=j then b*a i else 0) (n : ℕ) (i : S) :
    (E *ᵥ (J^n *ᵥ 1)) i = b^n * ∑ j, E i j * a j ^ n := by
  have hh (n : ℕ) (j : T) : (J^n *ᵥ 1) j = (b*a j)^n := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',←mulVec_mulVec,pow_succ']
      rw [mulVec,dotProduct]
      simp only [ha,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,ih]
  rw [mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun j _ => by rw [hh,mul_pow,mul_left_comm]

namespace Lane
variable (D : Lane S)
omit [DecidableEq S] in
theorem two_falls [Nonempty S] {f g h : S → ℝ} {a L C : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hL : ∀ i, L ≤ (D.K *ᵥ 1) i)
    (hb : D.b ≤ D.q*L) (hc : 2*C ≤ L-D.b) (he : ∀ i, f i + g i + h i ≤ C)
    (hd : ∀ n i, D.d n i = f i+g i*a^n+h i*(0:ℝ)^n) :
    ∀ n k, k ≤ D.M → 0 ≤ D.gain n k := by
  have hn (i) : 0 ≤ f i := hf i
  have hn' (i) : 0 ≤ g i := hg i
  have hn'' (i) : 0 ≤ h i := hh i
  let V (n : ℕ) := C * ((a^n - a^(n+1)) + ((0:ℝ)^n - 0^(n+1)))
  apply D.variation hL hb _ V
  · intro n i
    rw [hd,hd]
    have hu : 0 ≤ a^n-a^(n+1) := sub_nonneg.mpr (pow_le_pow_of_le_one ha.1 ha.2 (by omega))
    have hv : 0 ≤ (0:ℝ)^n-0^(n+1) :=
      sub_nonneg.mpr (pow_le_pow_of_le_one le_rfl one_pos.le (by omega))
    unfold V
    linarith only [mul_le_mul_of_nonneg_right (show g i ≤ C by
      linarith [he i,hn i,hn'' i]) hu,mul_le_mul_of_nonneg_right (show h i ≤ C by
      linarith [he i,hn i,hn' i]) hv]
  · intro n
    unfold V
    rw [←mul_sum,sum_add_distrib,sum_range_sub',sum_range_sub']
    have hC : 0 ≤ C := by
      obtain ⟨i⟩ := (inferInstance : Nonempty S)
      linarith [hn i,hn' i,hn'' i,he i]
    simp only [pow_zero]
    linarith only [hc,mul_nonneg hC (pow_nonneg ha.1 n),mul_nonneg hC (pow_nonneg (by norm_num : (0:ℝ) ≤ 0) n)]
  intro i
  change 0 ≤ D.d 0 i
  rw [hd]
  simp
  linarith [hn i,hn' i,hn'' i]

end Lane
end RenewableSelfRevision.Supply
