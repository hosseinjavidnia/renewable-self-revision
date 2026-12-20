import RenewableSelfRevision.Replacement.Flux
noncomputable section
namespace RenewableSelfRevision.Replacement
open Filter Topology
variable (N : ℕ) (r : ℝ)

/-- Either direction of effective replacement. Self-copies do not enter
the jump count. -/
def rate (j : ℕ) : ℝ := r*j*((N:ℝ)-j)/N

def holding (j : ℕ) : ℝ := 1/(2*rate N r j)

/-- h n j counts first successes in up to n effective changes, including
an immediate success at N. -/
def h : ℕ → ℕ → ℝ
  | 0,j => if j = N then 1 else 0
  | n+1,j => if j = N then 1 else if j = 0 then 0 else
      (h n (j-1)+h n (j+1))/2

/-- Elapsed time weighted by those same successful paths. Each initial
holding time is independent of the direction and the remaining clocks. -/
def u : ℕ → ℕ → ℝ
  | 0,_ => 0
  | n+1,j => if j = N ∨ j = 0 then 0 else
      (u n (j-1)+u n (j+1))/2 + holding N r j*h N (n+1) j

variable {N r}

theorem wait_pos {j : ℕ} (hr : 0 < r) (ha : 0 < j) (hb : j < N) :
    0 < holding N r j ∧ holding N r j ≤ N/(2*r) := by
  have hn : (0:ℝ) < N := by exact_mod_cast ha.trans hb
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast ha
  have h₂ : (1:ℝ) ≤ (N:ℝ) - j := by
    have hh : (j:ℝ)+1 ≤ N := by exact_mod_cast hb
    linarith
  have hj : (0:ℝ) < (N:ℝ) - j := by linarith
  rw [holding,rate]
  refine ⟨by positivity,?_⟩
  have hx := one_le_mul_of_one_le_of_one_le h₁ h₂
  field_simp
  nlinarith

theorem h_step (n i : ℕ) (hi : i+2 ≤ N) :
    h N (n+1) (i+1) = (h N n i + h N n (i+2))/2 := by
  simp only [h, show i+1 ≠ N by omega, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]

theorem u_step (n i : ℕ) (hi : i+2 ≤ N) :
    u N r (n+1) (i+1) = (u N r n i + u N r n (i+2))/2 + holding N r (i+1)*h N (n+1) (i+1) := by
  simp only [u, show i+1 ≠ N by omega, Nat.succ_ne_zero, or_self, if_false, Nat.add_sub_cancel]

theorem h_range (n j : ℕ) : h N n j ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing j with
  | zero => simp [h];split <;> simp
  | succ n ih =>
    rw [h];split_ifs
    · simp
    · simp
    obtain ⟨a,b⟩ := ih (j-1)
    obtain ⟨c,d⟩ := ih (j+1)
    constructor <;> linarith

theorem h_inc (n j : ℕ) : h N n j ≤ h N (n+1) j := by
  induction n generalizing j with
  | zero =>
    by_cases hj : j = N
    · simp [h,hj]
    simpa only [h,if_neg hj] using (h_range (N:=N) 1 j).1
  | succ n ih =>
    conv_lhs => rw [h]
    conv_rhs => rw [h]
    split_ifs <;> linarith [ih (j-1),ih (j+1)]

theorem u_inc (hr : 0 < r) (n j : ℕ) (hj : j ≤ N) :
    u N r n j ≤ u N r (n+1) j := by
  induction n generalizing j with
  | zero =>
    rw [u,u]
    split_ifs with he
    · exact le_rfl
    simp only [u,zero_add,zero_div]
    exact mul_nonneg (wait_pos hr (by omega) (by omega)).1.le (h_range _ _).1
  | succ n ih =>
    conv_lhs => rw [u]
    conv_rhs => rw [u]
    split_ifs with he
    · exact le_rfl
    exact add_le_add (by linarith [ih (j-1) (by omega),ih (j+1) (by omega)])
      (mul_le_mul_of_nonneg_left (h_inc _ _) (wait_pos hr (by omega) (by omega)).1.le)

theorem barrier (hr : 0 < r) (n j : ℕ) (hj : j ≤ N) :
    u N r n j ≤ (N/(2*r))*j*(N-j:ℝ) := by
  induction n generalizing j with
  | zero =>
    rw [u]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hj))
  | succ n ih =>
    rw [u]
    split_ifs with he
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hj))
    obtain ⟨hl,hu⟩ := wait_pos hr (j:=j) (N:=N) (by omega) (by omega)
    have hh := (mul_le_of_le_one_right hl.le (h_range (N:=N) (n+1) j).2).trans hu
    have ha := ih (j-1) (by omega)
    have hb := ih (j+1) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at ha
    rw [Nat.cast_add,Nat.cast_one] at hb
    linarith
end RenewableSelfRevision.Replacement
