import RenewableSelfRevision.Supply.Supremum
import RenewableSelfRevision.Supply.Hardware

/-! Stock indices 0 through M stand for actual stock 1 through M+1.
After each debit a fair flag yields zero or two. Zero stock prevents
the next service. The current service is counted even when it empties
the bin. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Matrix Sparse Filter Topology Set
open scoped Classical
variable {M : ℕ}

def mandatory (M : ℕ) : Matrix (Bin M) (Bin M) ℝ :=
  of fun i j =>
    (if j.val = min M (i.val+1) then 1/2 else 0) +
    (if i.val = j.val+1 then 1/2 else 0)

theorem mandatory_nn (M : ℕ) : NN (mandatory M) := by
  intro i j
  simp only [mandatory,of_apply]
  split_ifs <;> norm_num

theorem mandatory_reach (i j : Bin M) : reach (mandatory M) i j := by
  have h (n : ℕ) (hn : n ≤ M) :
      reach (mandatory M) 0 ⟨n,by omega⟩ ∧ reach (mandatory M) ⟨n,by omega⟩ 0 := by
    induction n with
    | zero => exact ⟨.refl,.refl⟩
    | succ n ih =>
      have h1 : 0 < mandatory M ⟨n,by omega⟩ ⟨n+1,by omega⟩ := by
        simp [mandatory,min_eq_right hn,show n ≠ n+1+1 by omega]
      have h2 : 0 < mandatory M ⟨n+1,by omega⟩ ⟨n,by omega⟩ := by
        simp [mandatory,show n ≠ min M (n+1+1) by omega]
      exact ⟨(ih (by omega)).1.tail h1,(ih (by omega)).2.head h2⟩
  exact (h i.val (by omega)).2.trans (h j.val (by omega)).1

theorem mandatory_mul (i : Bin M) (f : ℕ → ℝ) :
    (mandatory M *ᵥ fun j => f j.val) i =
      1/2 * f (min M (i.val+1)) + (if i.val = 0 then 0 else 1/2 * f (i.val-1)) := by
  let k : Bin M := ⟨min M (i.val+1),by omega⟩
  simp only [mandatory,mulVec,dotProduct,of_apply,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
  have h (j : Bin M) : j.val = min M (i.val+1) ↔ j = k := by rw [Fin.ext_iff]
  simp_rw [h]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  by_cases he : i.val = 0
  · simp [he,k]
  let l : Bin M := ⟨i.val-1,by omega⟩
  have hl (j : Bin M) : i.val = j.val+1 ↔ j = l := by
    rw [Fin.ext_iff]; simp only [l]; omega
  simp_rw [hl]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _),if_neg he]

theorem mandatory_gap (M : ℕ) : rho (mandatory M) < 1 := by
  apply strict_ceiling (mandatory_nn M) mandatory_reach
  · intro i
    change (mandatory M *ᵥ fun j => (fun _ : ℕ => (1:ℝ)) j.val) i ≤ 1
    rw [mandatory_mul i (fun _ => 1)]; split <;> norm_num
  refine ⟨0,?_⟩
  change (mandatory M *ᵥ fun j => (fun _ : ℕ => (1:ℝ)) j.val) 0 < 1
  rw [mandatory_mul (0 : Bin M) (fun _ => 1)]; norm_num

theorem mandatory_lub : IsLUB (range fun M => rho (mandatory M)) 1 := by
  apply limiting mandatory_gap
  refine ⟨1,fun M => ⟨M,?_⟩⟩
  let f (i : ℕ) := (i:ℝ)+1
  apply sub (mandatory_nn M) (w:=fun i => f i.val) ⟨0,by simp [f]⟩
  intro i
  rw [mandatory_mul,Pi.smul_apply,smul_eq_mul]
  have h : (if i.val = 0 then 0 else 1 / 2 * f (i.val - 1)) = (i.val:ℝ)/2 := by
    split
    · simp_all
    · unfold f; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h]
  rcases (show i.val ≤ M by omega).eq_or_lt with hM|hM
  · rw [min_eq_left (by omega),hM]
    simp only [f]
    field_simp
    linarith
  rw [min_eq_right hM]
  simp only [f,Nat.cast_add,Nat.cast_one]
  have hp : 0 < 1 / ((M:ℝ)+1) * ((i.val:ℝ)+1) := by positivity
  linarith

theorem mandatory_fails (i : Bin M) :
    Tendsto (fun n : ℕ => ((mandatory M ^ n) *ᵥ 1) i) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (((mandatory M ^ n) *ᵥ 1) i)^(1/(n:ℝ))) atTop
      (𝓝 (rho (mandatory M))) := by
  obtain ⟨c,C,hc,hC,h⟩ := irreducible_power (mandatory_nn M) mandatory_reach
  have hu := peak_nn (mandatory M) 1
  constructor
  · have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hu (mandatory_gap M)).const_mul C
    rw [mul_zero] at hh
    exact squeeze_zero (fun n => (mul_nonneg hc.le (pow_nonneg hu n)).trans (h i n).1)
      (fun n => (h i n).2) hh
  exact power_to_rate (k:=0) hc hC hu (fun n => by simpa using h i n)

end RenewableSelfRevision.Supply
