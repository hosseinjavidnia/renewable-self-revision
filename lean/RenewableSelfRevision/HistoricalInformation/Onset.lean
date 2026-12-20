import RenewableSelfRevision.HistoricalDynamics.Origin
import RenewableSelfRevision.HistoricalInformation.Innovation

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real Set Filter Topology Finset RenewableSelfRevision.HistoricalDynamics
open scoped Classical

variable {p f d r s t u w b L M B : ℝ}

theorem reset (hr : 0 ≤ r) (ht : p+f+r=1) (hp : 0 < p+f) :
    HasSum (fun n : ℕ => r^n*t) (t/(p+f)) := by
  have hh := (hasSum_geometric_of_lt_one hr (show r < 1 by linarith)).mul_right t
  rwa [show 1-r=p+f by linarith,←div_eq_inv_mul] at hh

theorem odds (hw : 0 < w) (hr : 0 ≤ r) (hs : r < s) :
    Tendsto (fun n : ℕ => w*s^n / (w*s^n+(1-w)*r^n)) atTop (𝓝 1) := by
  have hp := hr.trans_lt hs
  refine (selectionLimit hw (div_nonneg hr hp.le) ((div_lt_one hp).mpr hs)).congr ?_
  intro n
  rw [div_pow]
  field_simp
  
theorem ranking {p' s' ε : ℝ} (ha : |p'-p| ≤ ε) (hb : |s'-s| ≤ ε)
    (h : 2*ε < s-p) : p' < s' := by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]

theorem advantage (D : Finset ℕ) (weight loss : ℕ → ℝ)
    (h : s-r ≥ (∑ i ∈ D,weight i*loss i)-b)
    (hb : b < ∑ i ∈ D,weight i*loss i) : r < s := by linarith

theorem paid_window (C : ℝ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop,C*(n:ℝ)^2 < u*2^(3*n) := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (show (0:ℝ) ≤ 1/8 by norm_num)
    (by norm_num)).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hu)] with n hn
  rw [pow_mul,show (2:ℝ)^3 = 8 by norm_num,←div_lt_iff₀ (by positivity)]
  simpa only [one_div,inv_pow,←mul_assoc,←div_eq_mul_inv,←mul_div_assoc] using hn

theorem product_law {S : Type*} (A : Finset S) (h : S → Prop) :
    (∏ i ∈ A,if h i then (2:ℝ)/3 else 1/3) =
       2^(A.filter h).card / 3^A.card := by
  simp_rw [←ite_div]
  rw [prod_div_distrib,prod_const,←prod_filter,prod_const]

theorem active (h : 0 < b) (ht : 0 < t) (ha : b*t ≤ s) :
    0 < 1-exp (-(b*t)) ∧ 1-exp (-(b*t)) ≤ 1-exp (-s) :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith)),
    sub_le_sub_left (exp_le_exp.mpr (neg_le_neg ha)) _⟩

theorem eventual_onset (hp : 0 < p) (hd : 0 ≤ d) (hu : p + d ≤ 1)
    {v : ℕ → ℝ} (h0 : 0 ≤ v 0)
    (h : ∀ i, p + (1-p-d)*v i ≤ v (i+1)) (hB : ∀ i, v i ≤ B) :
    p/(p+d) ≤ B := by
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1-p-d by linarith) (by linarith))
  rw [sub_zero] at hh
  have hm := hh.const_mul (p/(p+d))
  rw [mul_one] at hm
  exact le_of_tendsto' hm fun n => (hybridBound hp hd hu h0 h n).trans (hB n)

theorem expected {a z : ℕ → ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (h0 : a 0 = 1) (ha : ∀ i, 0 ≤ a i) (hs : ∀ i, a (i+1) ≤ a i * (1-p))
    (hL : 0 ≤ L) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ L*a i) :
    Summable z ∧ ∑' i,z i ≤ L/p := by
  obtain ⟨_,_,hh,ht⟩ := conditionalWindows hp hu h0 ha hs
  have hu' := hh.mul_left L
  have hz' := Summable.of_nonneg_of_le (fun i => (hz i).1) (fun i => (hz i).2) hu'
  refine ⟨hz',(hz'.tsum_le_tsum (fun i => (hz i).2) hu').trans ?_⟩
  rw [tsum_mul_left,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ht hL

theorem conditional_time (hp : 0 < p) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hr : p/(p+d) ≤ r) (ht : t ≤ L/p) : t/r ≤ L*(p+d)/p^2 := by
  have hr' := (show 0 < p/(p+d) by positivity).trans_le hr
  apply le_trans (div_le_div_of_nonneg_right ht hr'.le)
  apply (div_le_div_of_nonneg_left (show 0 ≤ L/p by positivity)
    (show 0 < p/(p+d) by positivity) hr).trans
  apply le_of_eq
  field_simp

theorem dynkin (h : 0 < b) {z : ℕ → ℝ} (hs : Tendsto z atTop (𝓝 t))
    (hz : ∀ i, 0 ≤ M - b*z i) : t ≤ M/b := by
  exact le_of_tendsto' hs (fun i => (le_div_iff₀ h).mpr (by linarith [hz i]))

end RenewableSelfRevision.HistoricalInformation
