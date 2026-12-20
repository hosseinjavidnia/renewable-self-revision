import RenewableSelfRevision.TriangleAudit.Ledger

/-! Compensation for adaptive, full-support sampling. These inequalities
do not assume an algebraic form or asymptotic value of a decay factor. -/
noncomputable section
namespace RenewableSelfRevision.ExcursionStudy.Feedback
open Finset Real

theorem positive {r a d e : ℝ} (eq : r = 1-a*d+e)
    (ha : |a| ≤ 5/6) (hd : |d| ≤ 1.001) (he : |e| ≤ 1/2^30) :
    0 < r ∧ a*d - 1/2^30 ≤ -log r := by
  have hh : |a*d| ≤ 5/6 * 1.001 := by
    rw [abs_mul]
    exact mul_le_mul ha hd (abs_nonneg _) (by norm_num)
  rw [abs_le] at hh he
  have hr : 0 < r := by linarith
  exact ⟨hr,by linarith [log_le_sub_one_of_pos hr]⟩

/-- F = Z²/(L+1), L the remaining clock with its positive terminal offset.
The increment loses at most the two square charges in the registration. -/
theorem one {L z d : ℝ} (h : 0 < L) :
    5/2 * ((z+d)^2 / L - z^2/(L+1) - (z/L)^2 - d^2/L)
    ≤ (5*z/L)*d := by
  field_simp
  nlinarith [sq_nonneg z]

theorem path {n : ℕ} (X Y R : ℕ → ℝ) (start : X 0 = 0) (last : 0 ≤ X n)
    (pay : ∀ i < n, 5/2 * (X (i+1)-X i-Y i) - 1/2^30 ≤ - log (R i)) :
    -(5/2) * (∑ i ∈ range n, Y i) - n/2^30 ≤ ∑ i ∈ range n, -log (R i) := by
  have h := sum_le_sum (s := range n) fun i hi => pay i (mem_range.mp hi)
  rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_range_sub,start] at h
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  linarith

theorem moment {L z e v second : ℝ}
    (hL : 0 < L) (hl : L ≤ 2^28+512)
    (he : |e| ≤ 1/2^29)
    (hv : 0.249 ≤ v) (hs : second ≤ 1.003) :
    z^2 + 2*z*(e - 5*z*v/L) + second ≤ (1-2/L)*z^2 + 1.01 := by
  have ha := sq_nonneg (z/2 - 2*e*L)
  have he2 : e^2 ≤ (1/2^29:ℝ)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) he 2
  have hx : 4*e^2*L ≤ 0.007 := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left he2 (by norm_num : (0:ℝ) ≤ 4))
      hl hL.le (by positivity)).trans
    norm_num
  have hvv := mul_le_mul_of_nonneg_right hv (sq_nonneg z)
  have hss := mul_le_mul_of_nonneg_right hs hL.le
  have hxx := mul_le_mul_of_nonneg_right hx hL.le
  field_simp
  nlinarith [sq_nonneg z]

theorem maintain {L u v : ℝ} (h : 2 ≤ L)
    (hu : u ≤ 1.01 * L) (hv : v ≤ (1-2/L)*u + 1.01) :
    v ≤ 1.01 * (L-1) := by
  have hp : 0 < L := by linarith
  have hf : 0 ≤ 1-2/L := sub_nonneg.mpr (by rw [div_le_iff₀ hp]; linarith)
  refine hv.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hu hf) _).trans ?_)
  field_simp
  exact le_of_eq (by ring)

/-- The normalized stopped square increases by at most the indicated
inverse-square term in conditional expectation. -/
theorem stopped {L u v : ℝ} (h : 2 ≤ L) (hu : 0 ≤ u)
    (hv : v ≤ (1-2/L)*u + 1.01) :
    v / (L-1)^2 ≤ u / L^2 + 1.01 / (L-1)^2 := by
  have hp : 0 < L := by linarith
  have hq : 0 < L-1 := by linarith
  apply (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans
  field_simp
  linarith

theorem total {m t : ℝ} (hm : 128 ≤ m) (ht : t ≤ 2^28) :
    2*t/2^60 + 1.01 * (36/511 + 512/(m-65)^2 + 25*14/1600) < 1/2 := by
  have h : (63:ℝ)^2 ≤ (m-65)^2 := by nlinarith
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<63^2) h
  rw [show (512:ℝ)/(m-65)^2=512*(1/(m-65)^2) by ring]
  linarith

theorem truncate {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : |x-y| ≤ 1/2^34) :
    x^2 ≤ y^2 + 2/2^34 := by
  have h : |x+y| ≤ 2 := (abs_add_le ..).trans (by linarith)
  have he := mul_le_mul hd h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2^34)
  rw [←abs_mul,abs_le] at he
  linarith

theorem control {L z d k r e : ℝ} (h : 0 < L)
    (hr : r = 1 - (5*z/L)*d + e)
    (ha : |5*z/L| ≤ 5/6) (hd : |d| ≤ 1.001) (he : |e| ≤ 1/2^30)
    (hk : |k| ≤ 1) (hc : |5*z/L-k| ≤ 1/2^34) :
    5/2 * ((z+d)^2 / L - z^2/(L+1) - ((k^2+2/2^34)/25 + 1.003/L))
      - 1/2^30 ≤ -log r := by
  have pos := (positive hr ha hd he).2
  have hg := truncate (ha.trans (by norm_num)) hk hc
  have hh : (z/L)^2 ≤ (k^2+2/2^34)/25 := by
    rw [show (5*z/L)^2 = 25 * (z/L)^2 by ring] at hg
    linarith
  have he' : d^2 ≤ 1.003 := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans (by norm_num)
  linarith [one (z:=z) (d:=d) h,div_le_div_of_nonneg_right he' h.le]

/-- Summing the pointwise inequality gives a likelihood bound for any
prefix, in particular the prefix before the clipping rule takes effect. -/
theorem sumControl {n : ℕ} (X k R L : ℕ → ℝ) (start : X 0 = 0) (last : 0 ≤ X n)
    (pay : ∀ i < n, 5/2 * (X (i+1)-X i-((k i^2+2/2^34)/25 + 1.003/L i)) -
      1/2^30 ≤ - log (R i)) :
    -(5/2) * (((∑ i ∈ range n, k i^2) + 2*n/2^34)/25 +
      1.003 * (∑ i ∈ range n, 1/L i)) - n/2^30 ≤ ∑ i ∈ range n, -log (R i) := by
  have hh := path X (fun i => (k i^2+2/2^34)/25 + 1.003/L i) R start last pay
  rw [sum_add_distrib] at hh
  have eq : ∑ i ∈ range n, (k i^2+2/2^34)/25 =
      ((∑ i ∈ range n, k i^2) + 2*n/2^34)/25 := by
    simp_rw [div_eq_mul_inv]
    rw [←sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [eq] at hh
  simpa only [mul_sum,←mul_div_assoc,mul_one] using hh

theorem harmStep {L : ℝ} (h : 1 < L) :
    1/L ≤ log L - log (L-1) := by
  have h1 : 0 < L-1 := by linarith
  have hL : 0 < L := by linarith
  have he := log_le_sub_one_of_pos (div_pos h1 hL)
  rw [log_div h1.ne' hL.ne',sub_div,div_self hL.ne'] at he
  linarith

theorem harmonic {n : ℕ} (L : ℕ → ℝ) (hl : ∀ i < n, 1 < L i)
    (step : ∀ i < n, L (i+1) = L i - 1) :
    ∑ i ∈ range n, 1/L i ≤ log (L 0) - log (L n) := by
  have h (i : ℕ) (hi : i ∈ range n) : 1/L i ≤ (-log (L (i+1))) - (-log (L i)) := by
    rw [step i (mem_range.mp hi)]
    linarith [harmStep (hl i (mem_range.mp hi))]
  have hh := sum_le_sum h
  rw [sum_range_sub (fun i => -log (L i))] at hh
  linarith

end RenewableSelfRevision.ExcursionStudy.Feedback
