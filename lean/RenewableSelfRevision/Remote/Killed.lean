import RenewableSelfRevision.Heat.Port

/-! A killed walk with arbitrary real starting point and real mesh.
Its polygonal interpolation stays in a closed interval if and only if
all its vertices do. -/
noncomputable section
namespace RenewableSelfRevision.Remote.Killed
open Markov Markov.Law RobinPass Real Set
open scoped Classical

variable {x d h : ℝ} {w : List Bool}

def inside (d h x : ℝ) : List Bool → Prop
  | [] => x ∈ Icc 0 d
  | a::w => x ∈ Icc 0 d ∧ inside d h (x+h*Y () a) w

def mass (d h x : ℝ) (n : ℕ) := Q.probability n () (inside d h x)

theorem start (hh : inside d h x w) : x ∈ Icc 0 d := by
  cases w
  · exact hh
  exact hh.1

theorem cuts (d h x : ℝ) (w : List Bool) :
    inside d h x w ↔ ∀ m : ℕ, m ≤ w.length → x + h * Q.partialSum Y () w m ∈ Icc 0 d := by
  induction w generalizing x with
  | nil => simp [inside,prefix_sum]
  | cons a w ih =>
    rw [inside,ih]
    constructor
    · rintro ⟨hl,hu⟩ (_|n) hn
      · simpa [prefix_sum] using hl
      simpa [prefix_sum,mul_add,add_assoc] using hu n (by simpa using hn)
    intro hl
    exact ⟨by simpa [prefix_sum] using hl 0 (Nat.zero_le _),fun m hm => by
      simpa [prefix_sum,mul_add,add_assoc] using hl (m+1) (by simpa)⟩

theorem line_inside (hh : inside d h x w) (t : ℝ) : x+h*Q.line Y () w t ∈ Icc 0 d := by
  induction w generalizing t x with
  | nil => simpa [line] using start hh
  | cons a w ih =>
    rw [inside] at hh
    rw [line,show Q.dest () a = () from rfl,smul_eq_mul]
    rcases le_total t 1 with ht|ht
    · rw [Q.line_start _ _ _ (by linarith : t-1 ≤ 0),add_zero]
      have hr : 0 ≤ ramp t := le_min zero_le_one (le_max_left _ _)
      have hr' : ramp t ≤ 1 := min_le_left _ _
      have hc := (convex_Icc (𝕜:=ℝ) (0:ℝ) d) hh.1 (start hh.2)
        (sub_nonneg.mpr hr') hr (sub_add_cancel _ _)
      simpa only [smul_eq_mul,show (1-ramp t)*x+ramp t*(x+h*Y () a)=x+h*(ramp t*Y () a)
        by ring] using hc
    rw [show ramp t = 1 from min_eq_left (ht.trans (le_max_right _ _)),one_mul,mul_add,←add_assoc]
    exact ih hh.2 _

theorem killed (hx : x ∉ Icc 0 d) (h : ℝ) (n : ℕ) : mass d h x n = 0 := by
  have hn (w : List Bool) : ¬ inside d h x w := fun hu => hx (start hu)
  unfold mass probability
  simp only [if_neg (hn _)]
  exact Q.expect_const _ _ _

theorem initial (hx : x ∈ Icc 0 d) (h : ℝ) : mass d h x 0 = 1 := by
  simp [mass,probability,expect_zero,inside,hx]

theorem step (hx : x ∈ Icc 0 d) (h : ℝ) (n : ℕ) :
    mass d h x (n+1) = (mass d h (x+h) n + mass d h (x-h) n)/2 := by
  unfold mass probability
  rw [expect_succ,Fintype.sum_bool]
  simp only [inside,hx,true_and,Y,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg,
    sub_eq_add_neg,Q,smul_eq_mul]
  ring

def phi (d x : ℝ) := sin (π/d*x)
def freq (d h : ℝ) := cos (π/d*h)

theorem eigen (d h x : ℝ) :
    (phi d (x+h)+phi d (x-h))/2 = freq d h*phi d x := by
  rw [phi,phi,phi,freq,mul_add,mul_sub,sin_add,sin_sub]
  ring

theorem freq_nonneg (hd : 0 < d) (hh : 0 ≤ h) (hh' : 2*h ≤ d) : 0 ≤ freq d h := by
  apply cos_nonneg_of_mem_Icc
  have he : π/d*h = π*h/d := by ring
  rw [he]
  exact ⟨by linarith [show 0 ≤ π*h/d by positivity,pi_pos],
    (div_le_iff₀ hd).mpr (by nlinarith [pi_pos])⟩

theorem phi_positive (hx : x ∈ Ioo 0 d) : 0 < phi d x := by
  have hd := hx.1.trans hx.2
  exact sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hx.1)
    ((mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < π/d)).trans_eq (div_mul_cancel₀ _ hd.ne'))

theorem phi_nn (hd : 0 < d) (hx : x ∈ Icc 0 d) : 0 ≤ phi d x :=
  sin_nonneg_of_mem_Icc ⟨mul_nonneg (by positivity) hx.1,
    (mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ π/d)).trans_eq (div_mul_cancel₀ _ hd.ne')⟩

theorem phi_out (hd : 0 < d) (hx : x ∉ Icc 0 d) (hl : -d ≤ x) (hu : x ≤ d+d) :
    phi d x ≤ 0 := by
  have he := div_mul_cancel₀ π hd.ne'
  have hp : 0 < π/d := by positivity
  rcases lt_or_ge x 0 with h|h
  · rw [phi,←neg_nonneg,←sin_neg]
    exact sin_nonneg_of_mem_Icc ⟨by nlinarith,by nlinarith⟩
  have hh : d < x := lt_of_not_ge fun hn => hx ⟨h,hn⟩
  rw [phi,←sin_pi_sub,←neg_nonneg,←sin_neg]
  exact sin_nonneg_of_mem_Icc ⟨by linarith [mul_lt_mul_of_pos_left hh hp],
    by linarith [mul_le_mul_of_nonneg_left hu hp.le]⟩

end RenewableSelfRevision.Remote.Killed
