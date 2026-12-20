import RenewableSelfRevision.Ensemble.Bearing

open Real Set Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Hardware.Bearing
noncomputable section
namespace RenewableSelfRevision.Ensemble.Wear

/-- At time n the intact portion is χⁿ f n. The (n+1)-st service
finishes before its independent wear draw. -/
def broken (χ b : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => b*broken χ b f n + (1-χ)*χ^n*f (n+1)

def mass (χ b : ℝ) (f : ℕ → ℝ) (n : ℕ) := χ^n*f n + broken χ b f n

theorem losses (χ b : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    broken χ b f n =
      (1-χ)*∑ t ∈ range n, χ^t*f (t+1)*b^(n-1-t) := by
  induction n with
  | zero => simp [broken]
  | succ n ih =>
    rw [broken,ih,sum_range_succ,mul_left_comm b,mul_add,mul_sum]
    congr 1
    · apply congrArg ((1-χ)*·)
      apply sum_congr rfl
      intro t ht
      rw [show n+1-1-t = n-1-t+1 by have := mem_range.mp ht;omega,pow_succ',mul_left_comm]
    simp
    ring

theorem ordinary (b : ℝ) (f : ℕ → ℝ) (n : ℕ) : mass 1 b f n = f n := by
  simp [mass,losses]

variable {f g : ℕ → ℝ} {χ b r C : ℝ}

theorem mono (hχ : χ ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (h : ∀ i, f i ≤ g i) (n : ℕ) :
    mass χ b f n ≤ mass χ b g n := by
  have ht := sub_nonneg.mpr hχ.2
  have hu := hχ.1
  unfold mass
  simp_rw [losses]
  gcongr with i hi
  · exact h _
  exact h _

def main (χ b r : ℝ) (n : ℕ) := (χ*r)^n + (1-χ)*r*layers (χ*r) b n

theorem exact (χ b r C : ℝ) (n : ℕ) :
    mass χ b (fun t => C*r^t) n = C * main χ b r n := by
  simp only [mass,losses,main,layers_sum,mul_pow,pow_succ]
  rw [mul_add]
  congr 1
  · ring
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem intact (hχ : χ ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    χ^n*f n ≤ mass χ b f n := by
  rw [mass,losses]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hχ.2)
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hχ.1 _) (hf _)) (pow_nonneg hb _)))

theorem ordered (hχ : χ ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b)
    {c : ℝ} (h : ∀ i, c*r^i ≤ f i ∧ f i ≤ C*r^i) (n : ℕ) :
    c * main χ b r n ≤ mass χ b f n ∧ mass χ b f n ≤ C * main χ b r n := by
  simpa only [exact] using And.intro
    (mono hχ hb (f:=fun i => c*r^i) (fun i => (h i).1) n)
    (mono hχ hb (g:=fun i => C*r^i) (fun i => (h i).2) n)

theorem above (hχ : χ ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hh : b < χ*r) (n : ℕ) :
    (χ*r)^n ≤ main χ b r n ∧
    main χ b r n ≤ (1+(1-χ)*r/(χ*r-b))*(χ*r)^n := by
  have ht := mul_nonneg (sub_nonneg.mpr hχ.2) hr
  have hi := hb.trans hh.le
  unfold main
  constructor
  · apply le_add_of_nonneg_right
    rw [layers_sum]
    exact mul_nonneg ht (sum_nonneg fun i _ =>
      mul_nonneg (pow_nonneg hi _) (pow_nonneg hb _))
  rw [add_mul,one_mul,div_eq_mul_inv,mul_assoc ((1-χ)*r)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (layers_bound hb hh n) ht) _

theorem at_balance (hb : 0 < b) (hh : χ*r = b) (n : ℕ) :
    main χ b r n = (1+(1-χ)*r/b*n)*b^n := by
  unfold main
  rw [hh,layers_equal]
  cases n
  · simp
  rw [pow_succ,Nat.succ_sub_one]
  field_simp

theorem below (hχ : χ ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r)
    (hh : χ*r < b) (n : ℕ) :
    main χ b r n ≤ (1+(1-χ)*r/(b-χ*r))*b^n := by
  have ht := mul_nonneg (sub_nonneg.mpr hχ.2) hr
  have hi := mul_nonneg hχ.1 hr
  unfold main
  rw [add_mul,one_mul,div_eq_mul_inv,mul_assoc ((1-χ)*r)]
  have he : layers (χ*r) b n = layers b (χ*r) n := by
    apply mul_left_cancel₀ (sub_pos.mpr hh).ne'
    rw [layers_exact b]
    linarith [layers_exact (χ*r) b n]
  rw [he]
  exact add_le_add (pow_le_pow_left₀ hi hh.le _) (mul_le_mul_of_nonneg_left (layers_bound hi hh n) ht)

theorem residual (hχ : χ ∈ Set.Icc (0:ℝ) 1) (hb : 0 < b) (hr : 0 ≤ r)
    {n : ℕ} (hn : 0 < n) :
    ((1-χ)*r/b)*b^n ≤ main χ b r n := by
  have ht := mul_nonneg (sub_nonneg.mpr hχ.2) hr
  have hi := mul_nonneg hχ.1 hr
  unfold main
  refine le_add_of_nonneg_of_le (pow_nonneg hi _) ?_
  rw [layers_sum]
  have hh : b^(n-1) ≤ ∑ j ∈ range n, (χ*r)^j*b^(n-1-j) := by
    simpa using single_le_sum (f:=fun j => (χ*r)^j*b^(n-1-j))
      (s:=range n) (fun j _ => mul_nonneg (pow_nonneg hi _) (pow_nonneg hb.le _))
        (mem_range.mpr hn)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh ht)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ,Nat.succ_sub_one]
  field_simp

end RenewableSelfRevision.Ensemble.Wear
