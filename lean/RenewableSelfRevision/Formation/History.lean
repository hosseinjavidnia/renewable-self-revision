import RenewableSelfRevision.Formation.Visits

open Finset Filter Real Topology
noncomputable section
namespace RenewableSelfRevision.Formation

/-- Potential cohort before independent erosion. p n is the active mass
after n periods and w n is the first-exit mass at period n+1 weighted
by the remaining discounted disabled duration. -/
structure Cohort (ξ : ℝ) where
  p : ℕ → ℝ
  w : ℕ → ℝ
  entrance : p 0 = 1
  bound : ∀ n, p n ∈ Set.Icc (0:ℝ) 1
  exits : ∀ n, w n ∈ Set.Icc (0:ℝ) (1/(1-ξ))

namespace Cohort
variable {ξ : ℝ} (C : Cohort ξ)

def A := ∑' n : ℕ, ξ^n*C.p n
def T := C.A + ∑' n : ℕ, ξ^(n+1)*C.w n
def a := (∑' n : ℕ, ξ^n*C.p (n+1))/C.A
def h := (∑' n : ℕ, ξ^n*C.w n)/C.A

theorem finite {p : ℕ → ℝ} {M : ℝ} (he : ξ ∈ Set.Ico (0:ℝ) 1)
    (hp : ∀ n, p n ∈ Set.Icc (0:ℝ) M) : Summable (fun n : ℕ => ξ^n*p n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg he.1 _) (hp n).1)
    (fun n => mul_le_mul_of_nonneg_left (hp n).2 (pow_nonneg he.1 _))
    ((summable_geometric_of_lt_one he.1 he.2).mul_right M)

theorem identity (he : ξ ∈ Set.Ico (0:ℝ) 1) : Tenure ξ C.A C.T C.a C.h := by
  have hp := finite he C.bound
  have hh (n : ℕ) : 0 ≤ ξ^n*C.p n := mul_nonneg (pow_nonneg he.1 _) (C.bound n).1
  have ha : 0 < C.A := by
    exact lt_of_lt_of_le (b := ξ^0*C.p 0) (by simp [C.entrance]) (hp.le_tsum 0 fun n _ => hh n)
  refine ⟨ha,div_nonneg (tsum_nonneg fun n =>
    mul_nonneg (pow_nonneg he.1 _) (C.exits n).1) ha.le,?_,?_⟩
  · have hs : C.A = 1 + ξ * ∑' n : ℕ, ξ^n*C.p (n+1) := by
      conv_lhs => rw [A,hp.tsum_eq_zero_add]
      simp only [pow_zero,C.entrance,one_mul,pow_succ',mul_assoc,tsum_mul_left]
    rw [a, mul_assoc, mul_div_cancel₀ _ ha.ne']
    exact hs
  rw [h, mul_assoc, mul_div_cancel₀ _ ha.ne', T]
  simp only [pow_succ',mul_assoc,tsum_mul_left]

/-- From a primer the funded subevent controls average active retention,
even though an empty row alone need not meet that lower bound. -/
theorem primer (he : ξ ∈ Set.Ioo (0:ℝ) 1) {L : ℝ} (hl : L ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ n : ℕ, L^n ≤ C.p n) : L ≤ C.a := by
  have hi : ξ ∈ Set.Ico (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  have hh := C.identity hi
  have h1 := mul_nonneg hi.1 hl.1
  have h2 := (mul_le_of_le_one_right hi.1 hl.2).trans_lt hi.2
  have hu : (1-ξ*L)⁻¹ ≤ C.A := by
    rw [← tsum_geometric_of_lt_one h1 h2]
    exact (summable_geometric_of_lt_one h1 h2).tsum_le_tsum (fun n =>
      by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (h n) (pow_nonneg hi.1 _)) (finite hi C.bound)
  rw [hh.formula.1,inv_eq_one_div,one_div_le_one_div (sub_pos.mpr h2) hh.denom] at hu
  exact (mul_le_mul_iff_right₀ he.1).mp (by linarith)

theorem active_upper (he : ξ ∈ Set.Ico (0:ℝ) 1) {R : ℝ}
    (h : ∀ n, C.p (n+1) ≤ R*C.p n) : C.a ≤ R := by
  rw [a,div_le_iff₀ (C.identity he).active_pos,A,← tsum_mul_left]
  refine (finite he (fun n => C.bound (n+1))).tsum_le_tsum ?_ ((finite he C.bound).mul_left R)
  intro n
  exact (mul_le_mul_of_nonneg_left (h n) (pow_nonneg he.1 _)).trans_eq (by ring)

end Cohort
end RenewableSelfRevision.Formation
