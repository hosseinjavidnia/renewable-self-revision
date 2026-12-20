import RenewableSelfRevision.WitnessAudit.Phase

noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Ambient
open Finset Predictor Real
open scoped ENNReal
variable {p a b μ t : ℝ} {n i j k : ℕ}

def atom (μ : ℝ) (n : ℕ) := ENNReal.ofReal (poisson μ n)
def thin (p : ℝ) (n k : ℕ) :=
  ENNReal.ofReal (p^k*(1-p)^(n-k)*n.choose k)
def fresh (μ : ℝ) (k j : ℕ) := if k ≤ j then atom μ (j-k) else 0
def transition (μ p : ℝ) (i j : ℕ) :=
  ∑' k, thin p i k * fresh (μ*(1-p)) k j

theorem positive (hm : 0 < μ) (k : ℕ) : 0 < atom μ k :=
  ENNReal.ofReal_pos.mpr (by unfold poisson; positivity)

theorem mass (hm : 0 ≤ μ) : ∑' k, atom μ k = 1 := by
  unfold atom
  rw [← ENNReal.ofReal_tsum_of_nonneg (poisson_nn hm) (poisson_sum _).summable,
    (poisson_sum _).tsum_eq,ENNReal.ofReal_one]

theorem thin_mass (hp : 0 ≤ p) (hu : p ≤ 1) (i : ℕ) : ∑' k, thin p i k = 1 := by
  rw [tsum_eq_sum (s:=range (i+1))]
  · unfold thin
    have := sub_nonneg.mpr hu
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),←add_pow]
    simp
  intro k hk
  rw [mem_range] at hk
  simp [thin,Nat.choose_eq_zero_of_lt (by omega : i < k)]

theorem fresh_mass (hm : 0 ≤ μ) (k : ℕ) : ∑' j, fresh μ k j = 1 := by
  have hin : Function.Injective (fun j => k+j) := fun _ _ h => Nat.add_left_cancel h
  have hs : Function.support (fresh μ k) ⊆ Set.range (fun j => k+j) := by
    intro i hi
    have hu : k ≤ i := by
      by_contra hl
      exact hi (if_neg hl)
    exact ⟨i-k,Nat.add_sub_of_le hu⟩
  rw [← hin.tsum_eq hs,← mass hm]
  exact tsum_congr fun j => by simp [fresh]

theorem kernel (hm : 0 ≤ μ) (hp : 0 ≤ p) (hu : p ≤ 1) (i : ℕ) :
    ∑' j, transition μ p i j = 1 := by
  unfold transition
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left,fresh_mass (mul_nonneg hm (sub_nonneg.mpr hu)),mul_one]
  exact thin_mass hp hu i

theorem split (hm : 0 ≤ μ) (hp : 0 ≤ p) (i k : ℕ) :
    atom μ i * thin p i k = atom (μ*p) k * fresh (μ*(1-p)) k i := by
  by_cases hk : k ≤ i
  · rw [fresh,if_pos hk,thin,atom,atom,atom,←ENNReal.ofReal_mul (poisson_nn hm _),
      ←ENNReal.ofReal_mul (poisson_nn (mul_nonneg hm hp) _)]
    congr 1
    unfold poisson
    have hf : (i.choose k:ℝ) * k.factorial * (i-k).factorial = i.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have he : exp (-μ) = exp (-(μ*p)) * exp (-(μ*(1-p))) := by
      rw [←exp_add]; congr 1; ring
    rw [he,mul_pow,mul_pow]
    have hq : μ^i = μ^k*μ^(i-k) := by rw [←pow_add,Nat.add_sub_of_le hk]
    rw [hq]
    field_simp
    rw [← hf]
    ring
  simp [thin,fresh,hk,Nat.choose_eq_zero_of_lt (not_le.mp hk)]

theorem symmetry (hm : 0 ≤ μ) (hp : 0 ≤ p) (i j : ℕ) :
    atom μ i * transition μ p i j = atom μ j * transition μ p j i := by
  unfold transition
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [←mul_assoc,←mul_assoc,split hm hp,split hm hp,mul_right_comm]

theorem invariant (hm : 0 ≤ μ) (hp : 0 ≤ p) (hu : p ≤ 1) (j : ℕ) :
    ∑' i, atom μ i * transition μ p i j = atom μ j := by
  simp_rw [fun i => symmetry hm hp i j,ENNReal.tsum_mul_left,kernel hm hp hu,mul_one]

theorem support (hm : 0 < μ) (hu : p < 1) (i j : ℕ) : 0 < transition μ p i j := by
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (f:=fun k => thin p i k * fresh (μ*(1-p)) k j) 0)
  rw [fresh,if_pos (Nat.zero_le _)]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by have := sub_pos.mpr hu; simp; positivity)).ne'
    (positive (mul_pos hm (sub_pos.mpr hu)) _).ne'

end RenewableSelfRevision.WitnessAudit.Ambient
