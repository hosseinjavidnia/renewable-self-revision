import RenewableSelfRevision.Heat.Basic

/-! Discrete cosine orthogonality at the half-step reflecting wall.
There are N+1 live sites and an absorbing site at N+1. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Finset

def d (N : ℕ) := (N:ℝ)+3/2
def angle (N j : ℕ) := k j / d N
def basis (N j i : ℕ) := cos (angle N j * ((i:ℝ)+1/2))

theorem d_pos (N : ℕ) : 0 < d N := by unfold d; positivity

theorem k_pos (j : ℕ) : 0 < k j := by unfold k; positivity

theorem angle_pos (N j : ℕ) : 0 < angle N j := div_pos (k_pos j) (d_pos N)

theorem angle_lt {N j : ℕ} (hj : j ≤ N) : angle N j < π := by
  rw [angle,div_lt_iff₀ (d_pos N),k,mul_comm _ π]
  apply mul_lt_mul_of_pos_left _ pi_pos
  unfold d
  linarith [(Nat.cast_le.mpr hj : (j:ℝ) ≤ N)]

theorem odd_sum (n : ℕ) (z : ℝ) :
    2 * sin z * ∑ j ∈ range n, cos ((2*j+1)*z) = sin (2*n*z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    have h := sin_add ((2*n+1)*z) z
    have h' := sin_sub ((2*n+1)*z) z
    rw [show (2*n+1)*z + z = 2*((n:ℝ)+1)*z by ring] at h
    rw [show (2*n+1)*z - z = 2*n*z by ring] at h'
    linarith

theorem mode_sum {N m : ℕ} (hm : 0 < m) (hm' : m < 2*N+3) :
    ∑ j ∈ range (N+1), cos (angle N j * m) = -((-1:ℝ)^m)/2 := by
  let z := (m:ℝ)*π/(2*d N)
  have hz : 0 < z := by unfold z d; positivity
  have hz' : z < π := by
    rw [show z = _ from rfl,div_lt_iff₀ (mul_pos two_pos (d_pos N)),mul_comm]
    apply mul_lt_mul_of_pos_left _ pi_pos
    unfold d
    have h : (m:ℝ) < 2*N+3 := by exact_mod_cast hm'
    linarith
  have he (j : ℕ) : angle N j * m = (2*j+1)*z := by
    unfold angle k z
    field_simp
  have e : 2*((N+1:ℕ):ℝ)*z = m*π-z := by
    have hn : 2*d N*z = m*π := mul_div_cancel₀ _ (mul_pos two_pos (d_pos N)).ne'
    rw [Nat.cast_succ]
    unfold d at hn
    linarith
  have h := odd_sum (N+1) z
  rw [e,sin_nat_mul_pi_sub] at h
  simp_rw [he]
  apply mul_left_cancel₀ (sin_pos_of_pos_of_lt_pi hz hz').ne'
  linarith

theorem double_mode (N j i l : ℕ) (h : i ≤ l) :
    2 * (basis N j i * basis N j l) =
      cos (angle N j * (↑(l-i) : ℝ)) + cos (angle N j * (↑(l+i+1) : ℝ)) := by
  have he := cos_sub (angle N j * ((l:ℝ)+1/2)) (angle N j * ((i:ℝ)+1/2))
  have he' := cos_add (angle N j * ((l:ℝ)+1/2)) (angle N j * ((i:ℝ)+1/2))
  rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rw [show angle N j * ((l:ℝ)-i) = angle N j * ((l:ℝ)+1/2) - angle N j * ((i:ℝ)+1/2) by ring,
      show angle N j * ((l:ℝ)+i+1) = angle N j * ((l:ℝ)+1/2) + angle N j * ((i:ℝ)+1/2) by ring]
  unfold basis
  linarith

theorem orthogonal_le {N i l : ℕ} (h : i ≤ l) (hl : l ≤ N) :
    ∑ j ∈ range (N+1), basis N j i * basis N j l = if i=l then d N/2 else 0 := by
  have he := sum_congr (s₁:=range (N+1)) rfl (fun j _ => double_mode N j i l h)
  rw [← mul_sum,sum_add_distrib,mode_sum (m:=l+i+1) (by omega) (by omega)] at he
  rcases h.eq_or_lt with rfl | h'
  · have hp : (-1:ℝ)^(i+i+1) = -1 := by rw [← two_mul,pow_succ,pow_mul]; norm_num
    simp only [hp,tsub_self,Nat.cast_zero,mul_zero,cos_zero,sum_const,card_range,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,mul_one] at he
    rw [if_pos rfl,d]
    linarith
  · have hp : (-1:ℝ)^(l+i+1) = -((-1:ℝ)^(l-i)) := by
      rw [show l+i+1=l-i+2*i+1 by omega,pow_succ,pow_add,pow_mul]
      norm_num
    rw [mode_sum (m:=l-i) (by omega) (by omega),hp] at he
    rw [if_neg h'.ne]
    linarith

theorem orthogonal {N i l : ℕ} (hi : i ≤ N) (hl : l ≤ N) :
    ∑ j ∈ range (N+1), basis N j i * basis N j l = if i=l then d N/2 else 0 := by
  rcases le_total i l with h|h
  · exact orthogonal_le h hl
  · simp_rw [mul_comm (basis N _ i),eq_comm (a:=i) (b:=l)]
    exact orthogonal_le h hi

end RenewableSelfRevision.Heat
