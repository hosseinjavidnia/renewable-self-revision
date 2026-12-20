import RenewableSelfRevision.Ensemble.High
import RenewableSelfRevision.Ensemble.Marked

open Finset Filter Topology RenewableSelfRevision.Ensemble RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

/- In an arbitrary implementation a power opening can exhaust the only
pellet while failing to engage the producer. Discount the empty endpoint
as well as the actual production mark. -/
variable {I A : Type*} [Fintype A] (P : Marked I A) (stock : I → Bool)
  {D : ℝ}

def weight (x : Bool) : ℝ := if x then 1 else 0.7
def rate (D : ℝ) := 0.7*D+0.3*0.507

structure Test (D : ℝ) : Prop where
  low : 0.501 ≤ rate D * 0.7
  all : ∀ i, ∑ j, P.p i j ≤ D
  empty : ∀ i, stock i = false → ∑ j, P.p i j ≤ 0.501
  retain : ∀ i, stock i = true →
    ∑ j, (if P.mark i j = 0 ∧ stock (P.next i j) = true then P.p i j else 0) ≤ 0.507

theorem floor (x : Bool) : weight x ∈ Set.Icc (0.7:ℝ) 1 := by
  cases x <;> norm_num [weight]

omit [Fintype A] in
theorem discounted (i : I) (j : A) :
    P.p i j * (1/2)^P.mark i j * weight (stock (P.next i j)) ≤
    0.7*P.p i j + 0.3*(if P.mark i j = 0 ∧ stock (P.next i j) = true then P.p i j else 0) := by
  have hn := P.nn i j
  by_cases h : P.mark i j = 0
  · cases stock (P.next i j) <;> simp [h,weight] <;> linarith
  have he : (1/2:ℝ)^P.mark i j ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show 1 ≤ P.mark i j by omega)
  simp only [h,false_and,if_false,mul_zero,add_zero]
  exact (mul_le_of_le_one_right (by positivity) (floor _).2).trans
    (by linarith [mul_le_mul_of_nonneg_left he hn])

variable {P stock}

theorem Test.row (t : Test P stock D) (i : I) :
    ∑ j, P.p i j * (1/2)^P.mark i j * weight (stock (P.next i j)) ≤
      rate D * weight (stock i) := by
  cases h : stock i
  · refine le_trans (sum_le_sum (g:=P.p i) ?_) ((t.empty i h).trans t.low)
    intro j _
    have hn := P.nn i j
    refine (mul_le_of_le_one_right (by positivity) (floor _).2).trans ?_
    exact mul_le_of_le_one_right hn (pow_le_one₀ (by norm_num) (by norm_num))
  refine (sum_le_sum fun j _ => discounted P stock i j).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  simp only [weight,if_true,mul_one,rate]
  linarith only [t.all i,t.retain i h]

theorem Test.loss (t : Test P stock D) (n k : ℕ) (i : I) (c : ℝ) (hc : 0 ≤ c) :
    P.path n i k (fun j => c*(1/2)^j) ≤ c*(1/2)^k * (rate D)^n * weight (stock i) / 0.7 := by
  have hr : 0 ≤ rate D := by linarith [t.low]
  induction n generalizing k i with
  | zero =>
    rw [Marked.path,pow_zero,mul_one,le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (floor _).1 (by positivity)
  | succ n ih =>
    rw [Marked.path]
    refine le_trans (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (ih (k+P.mark i j) (P.next i j)) (P.nn i j))) ?_
    have he := mul_le_mul_of_nonneg_left (t.row i)
      (show 0 ≤ c*(1/2)^k*(rate D)^n / 0.7 by positivity)
    rw [mul_sum] at he
    rw [pow_succ]
    refine le_trans (le_of_eq ?_) (he.trans_eq (by ring))
    exact sum_congr rfl fun j _ => by rw [pow_add];ring

theorem Test.count (t : Test P stock D) (n : ℕ) (i : I) :
    P.path n i 0 (fun _ => 1) - (1.045*rate D)^n / 0.7 ≤ P.frequent n i (n/16) := by
  have hr : 0 ≤ rate D := by linarith [t.low]
  have hc : 0 ≤ (1.045:ℝ)^n := by positivity
  have hh := t.loss n 0 i _ hc
  rw [pow_zero,mul_one] at hh
  have h := hh.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (floor _).2) (by norm_num))
  rw [←mul_pow] at h
  refine (sub_le_sub_left h _).trans ?_
  rw [←Marked.sub,Marked.frequent]
  refine P.mono _ _ _ (fun j => ?_)
  split
  · exact sub_le_self _ (by positivity)
  exact sub_nonpos.mpr ((count16 n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hc))

theorem discount_check (i : Plant) :
    0.501 ≤ rate i.upper * 0.7 ∧
    1.045*rate i.upper < 0.995^2*(match i with | .catalyst => 0.787 | .exchange => 0.907) := by
  cases i <;> norm_num [rate,Plant.upper]

end RenewableSelfRevision.ReadoutAudit


namespace RenewableSelfRevision.ReadoutAudit

variable {I A : Type*} [Fintype A] [Fintype I] {P : Marked I A}
    {stock : I → Bool} {D : ℝ}

/-- The exceptional mass on the entire support has an exponentially small
upper bound, regardless of the initial distribution of the hardware. -/
theorem Test.total (t : Test P stock D) (n : ℕ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * P.path n i 0 (fun _ => 1)) -
      (∑ i, w i) * ((1.045*rate D)^n / 0.7) ≤
    ∑ i, w i * P.frequent n i (n/16) := by
  rw [sum_mul,←sum_sub_distrib]
  exact sum_le_sum fun i _ => by
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (t.count n i) (hw i)

theorem Test.many (t : Test P stock D) {r₀ c C : ℝ} (hc : 0 < c)
    (h : 1.045*rate D < r₀) :
    ∀ᶠ n in atTop, ∀ (w : I → ℝ) (s : ℝ), (∀ i, 0 ≤ w i) → 0 ≤ s →
      ∑ i, w i ≤ C*s →
      c*s*r₀^n ≤ ∑ i, w i * P.path n i 0 (fun _ => 1) →
      (∑ i, w i * P.path n i 0 (fun _ => 1))/2 ≤
        ∑ i, w i * P.frequent n i (n/16) := by
  have hr : 0 ≤ 1.045*rate D := by linarith [t.low]
  filter_upwards [suppress (K:=C/0.7) hr h (half_pos hc)] with n hn
  intro w s hw hs hm he
  refine le_trans ?_ (t.total n w hw)
  have hh : (∑ i, w i) * ((1.045*rate D)^n / 0.7) ≤
      (∑ i, w i * P.path n i 0 (fun _ => 1))/2 := by
    calc
      _ ≤ C*s*((1.045*rate D)^n/0.7) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = s*(C/0.7*(1.045*rate D)^n) := by ring
      _ ≤ s*(c/2*r₀^n) := mul_le_mul_of_nonneg_left hn.le hs
      _ ≤ _ := by linarith only [he]
  linarith only [hh]

/-- A single-use path with a severed compressor can have no credited
mark, despite service probability above the proposed one-row ceiling. -/
def broken : Marked Bool Unit where
  p x _ := if x then 0.995*0.79 else 0.41
  next _ _ := false
  mark _ _ := 0
  nn := by intro x j;cases x <;> norm_num

theorem single_use :
    Test broken id Plant.catalyst.upper ∧
    0.507 < broken.path 1 true 0 (fun j => if j = 0 then 1 else 0) := by
  constructor
  · constructor
    · exact (discount_check .catalyst).1
    · intro i;cases i <;> norm_num [broken,Plant.upper]
    · intro i h;cases i <;> norm_num [broken] at *
    intro i _;simp [broken];norm_num
  norm_num [broken,Marked.path]
end RenewableSelfRevision.ReadoutAudit
