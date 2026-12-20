import RenewableSelfRevision.Report.Distinct
import RenewableSelfRevision.Learning.Hoeffding

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical

variable {ι : Type*} (x : ι → ℝ)

def sample (s : Finset ι) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ∑ i ∈ s, sample (s.erase i) n (fun a => f (x i+a))

theorem sample_mono (s : Finset ι) (n : ℕ) {f g : ℝ → ℝ} (h : ∀ a, f a ≤ g a) :
    sample x s n f ≤ sample x s n g := by
  induction n generalizing s f g with
  | zero => exact h _
  | succ n ih =>
    rw [sample,sample]
    exact sum_le_sum fun _ _ => ih _ fun _ => h _

theorem sample_exp (s : Finset ι) (n : ℕ) (u z a : ℝ) :
    sample x s n (fun y => exp (2*z*(y-n*u)-n*(z^2/2)+a)) =
      exp a * products (fun i => exp (2*z*(x i-u)-z^2/2)) s n := by
  induction n generalizing s a with
  | zero => simp [sample,products]
  | succ n ih =>
    rw [sample,products,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he (y : ℝ) : 2*z*(x i+y-↑(n+1:ℕ)*u)-↑(n+1:ℕ)*(z^2/2)+a =
        2*z*(y-n*u)-n*(z^2/2)+(a+(2*z*(x i-u)-z^2/2)) := by push_cast; ring
    simp_rw [he]
    rw [ih,Real.exp_add,mul_assoc]

theorem sample_mass (s : Finset ι) {n : ℕ} (hn : n ≤ s.card) (c : ℝ) :
    sample x s n (fun _ => c) = c*s.card.descFactorial n := by
  induction n generalizing s with
  | zero => simp [sample]
  | succ n ih =>
    rw [sample]
    have he (i) (hi : i ∈ s) : sample x (s.erase i) n (fun _ => c) =
        c*(s.card-1).descFactorial n := by
      rw [ih (s.erase i) (by rw [card_erase_of_mem hi]; omega),card_erase_of_mem hi]
    rw [sum_congr rfl he, sum_const,nsmul_eq_mul]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show s.card ≠ 0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.succ_descFactorial_succ]
    push_cast
    ring

variable {s : Finset ι} {n : ℕ} {u : ℝ}

theorem distinct_exponential (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hs : 0 < s.card)
    (hu : 0 ≤ u ∧ u ≤ 1) (ha : ∑ i ∈ s, x i = s.card * u)
    (hn : n ≤ s.card) (z : ℝ) :
    products (fun i => exp (2*z*(x i-u)-z^2/2)) s n / s.card.descFactorial n ≤ 1 := by
  let w := fun i => exp (2*z*(x i-u)-z^2/2)
  have hw (i) : 0 ≤ w i := (exp_pos _).le
  have hh (i : ι) (_ : i ∈ s) :
      w i ≤ 1 + Learning.chordSlope z (2*u-1)*((2*x i-1)-(2*u-1)) := by
    have hc := Learning.hoeffding_chord (u:=2*u-1) (x:=2*x i-1)
      (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)
      (abs_le.mpr ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩) z
    rwa [show z*((2*x i-1)-(2*u-1)) = 2*z*(x i-u) by ring] at hc
  have hi := sum_le_sum hh
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ha,
    sum_const, sum_const,nsmul_eq_mul,nsmul_eq_mul] at hi
  refine (distinct_bound w hw s n hn).trans (pow_le_one₀
    (div_nonneg (sum_nonneg fun i _ => hw i) (Nat.cast_nonneg _)) ?_)
  rw [div_le_one (by positivity)]
  linarith

theorem sample_tail (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hs : 0 < s.card)
    (hu : 0 ≤ u ∧ u ≤ 1) (ha : ∑ i ∈ s, x i = s.card * u)
    (hn : n ≤ s.card) (z : ℝ) :
    sample x s n (fun y => if n*z^2 ≤ 2*z*(y-n*u) then 1 else 0) /
      s.card.descFactorial n ≤ exp (-(n*(z^2/2))) := by
  let c := -(n*(z^2/2))
  have hg (y : ℝ) : (if n*z^2 ≤ 2*z*(y-n*u) then (1:ℝ) else 0)
      ≤ exp (2*z*(y-n*u)-n*(z^2/2)+c) := by
    split_ifs with h
    · exact Real.one_le_exp_iff.mpr (by unfold c; linarith)
    exact (exp_pos _).le
  have hh := sample_mono x s n hg
  rw [sample_exp] at hh
  refine le_trans (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) ?_
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right (exp_pos _).le (distinct_exponential x hx hs hu ha hn z)

theorem one_tail (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hs : 0 < s.card)
    (hu : 0 ≤ u ∧ u ≤ 1) (ha : ∑ i ∈ s, x i = s.card * u)
    (hn : n ≤ s.card) {d : ℝ} (hd : 0 ≤ d) {σ : ℝ} (hσ : σ^2 = 1) :
    sample x s n (fun y => if n*d ≤ σ*(y-n*u) then 1 else 0) /
      s.card.descFactorial n ≤ exp (-(2*n*d^2)) := by
  have he : (2*d*σ)^2 = 4*d^2 := by rw [mul_pow,hσ]; ring
  have hh := sample_tail x hx hs hu ha hn (2*d*σ)
  rw [show -(n*((2*d*σ)^2/2)) = -(2*n*d^2) by rw [he]; ring] at hh
  refine le_trans (div_le_div_of_nonneg_right (sample_mono x s n ?_) (Nat.cast_nonneg _)) hh
  intro y
  split_ifs with h h' h'
  · exact le_rfl
  · have hb := mul_le_mul_of_nonneg_left h hd
    rw [he] at h'
    linarith
  · norm_num
  · exact le_rfl

theorem two_arms {y x v u r : ℝ} (h : r ≤ |(y-x)-(v-u)|) :
    r/2 ≤ (y-v) ∨ r/2 ≤ -(y-v) ∨ r/2 ≤ (x-u) ∨ r/2 ≤ -(x-u) := by
  rcases le_abs.mp h with h|h <;> by_contra! h' <;> linarith

theorem block_price (b n : ℕ) (d : ℝ) :
    b*(4*exp (-(2*n*(d/2)^2))) = 4*b*exp (-(n*d^2)/2) := by
  rw [show -(2*n*(d/2)^2) = -(n*d^2)/2 by ring]
  ring

end RenewableSelfRevision.Report

