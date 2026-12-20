import RenewableSelfRevision.Kinetic.Guard

/-! A rational tilt, a uniform exposure tolerance and explicit width bounds.
All choices below can be made from the physical box and error budgets. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Precision
open Set Real Filter Topology
open scoped Classical

variable {s n A L H r x ε : ℝ}

def left (s L n A : ℝ) := (s*n-L)/((exp s-1)*A)
def right (s L n A : ℝ) := (s*n+L)/((1-exp (-s))*A)
def penalty (s L : ℝ) := L/(exp s-1) + L/(1-exp (-s))
def slack (s L H : ℝ) := min 1 (L/((exp s-1)*H))

theorem slopes (hs : 0 < s) :
    s/(exp s-1) < 1 ∧ 1 < s/(1-exp (-s)) ∧ s/(1-exp (-s))-s/(exp s-1) = s := by
  have ht := add_one_lt_exp hs.ne'
  have hu := add_one_lt_exp (neg_ne_zero.mpr hs.ne')
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have hm := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  refine ⟨(div_lt_one hp).mpr (by linarith),(one_lt_div hm).mpr (by linarith),?_⟩
  rw [exp_neg]
  field_simp

theorem spread (hs : 0 < s) (L n A : ℝ) :
    right s L n A - left s L n A = (s*n+penalty s L)/A := by
  rw [right,left,←div_div,←div_div,←sub_div]
  congr 1
  rw [add_div,sub_div,penalty,show s*n/(1-exp (-s)) = s/(1-exp (-s))*n by ring,
    show s*n/(exp s-1) = s/(exp s-1)*n by ring]
  linarith [congrArg (fun z : ℝ => z*n) (slopes hs).2.2]

theorem slack_pos (hs : 0 < s) (hl : 0 < L) (hh : 0 < H) : 0 < slack s L H :=
  lt_min zero_lt_one (div_pos hl (mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr hs)) hh))

theorem center (hs : 0 < s) (hr : 0 < r) (hH : r ≤ H) (hn : 2*H < n)
    (ha : |A-n/r| < slack s L H) :
    n/(2*H) < A ∧ left s L n A < r ∧ r < right s L n A := by
  have hh := hr.trans_le hH
  have hn' : 0 < n := by linarith
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have hm := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  obtain ⟨ha',ha''⟩ := lt_min_iff.mp ha
  have hx : n/(2*H) < A := by
    have hu := one_lt_div (mul_pos (by norm_num : (0:ℝ)<2) hh) |>.mpr hn
    have hv := div_le_div_of_nonneg_left hn'.le hr hH
    rw [show n/H = 2*(n/(2*H)) by ring] at hv
    linarith [(abs_lt.mp ha').1]
  have hA := lt_trans (show 0 < n/(2*H) by positivity) hx
  have hD : |A-n/r| *((exp s-1)*H) < L := (lt_div_iff₀ (mul_pos hp hh)).mp ha''
  have hg : (1-exp (-s)) ≤ exp s-1 := by
    linarith [add_one_lt_exp hs.ne',add_one_lt_exp (neg_ne_zero.mpr hs.ne')]
  have ha₁ : |(A-n/r)*((exp s-1)*r)| < L := by
    rw [abs_mul,abs_of_pos (mul_pos hp hr)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hH hp.le) (abs_nonneg _)) hD
  have ha₂ : |(A-n/r)*((1-exp (-s))*r)| < L := by
    rw [abs_mul,abs_of_pos (mul_pos hm hr)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul hg hH hr.le hp.le) (abs_nonneg _)) hD
  rw [sub_mul,show n/r*((exp s-1)*r)=n*(exp s-1) by field_simp] at ha₁
  rw [sub_mul,show n/r*((1-exp (-s))*r)=n*(1-exp (-s)) by field_simp] at ha₂
  rw [left,right,div_lt_iff₀ (mul_pos hp hA),lt_div_iff₀ (mul_pos hm hA)]
  refine ⟨hx,?_,?_⟩
  · linarith [(abs_lt.mp ha₁).1,mul_lt_mul_of_pos_left (add_one_lt_exp hs.ne') hn']
  linarith [(abs_lt.mp ha₂).2,mul_lt_mul_of_pos_left (add_one_lt_exp
    (neg_ne_zero.mpr hs.ne')) hn']

theorem thin (hs : 0 < s) (hr : 0 < r) (hH : r ≤ H) (hn : 2*H < n)
    (hs' : s < ε/(12*H)) (he : 0 < ε) (hn' : 12*H*penalty s L/ε < n)
    (ha : |A-n/r| < slack s L H) :
    left s L n A < r ∧ r < right s L n A ∧ right s L n A - left s L n A < ε/3 := by
  have hh := hr.trans_le hH
  obtain ⟨hA,h₁,h₂⟩ := center hs hr hH hn ha
  have hn₀ : 0 < n := by linarith
  have ha₀ : 0 < A := lt_trans (by positivity) hA
  refine ⟨h₁,h₂,?_⟩
  rw [spread hs,div_lt_iff₀ ha₀]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hA.le (by positivity))
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hs') hn₀,
    (div_lt_iff₀ he).mp hn']

end RenewableSelfRevision.Kinetic.Precision
