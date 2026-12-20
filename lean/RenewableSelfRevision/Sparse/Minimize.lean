import RenewableSelfRevision.Sparse.Stationary

noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology
variable {B : ℕ} {k : ℝ}

def start (B : ℕ) := π / (2*(B:ℝ)+3)
def finish (B : ℕ) := π / ((B:ℝ)+2)

theorem start_mem (B : ℕ) : start B ∈ domain B := by
  refine ⟨by unfold start; positivity,?_⟩
  apply div_lt_div_of_pos_left pi_pos (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) B]

theorem start_ratio (B : ℕ) : ratio B (start B) = 1 := by
  have hh : ((B:ℝ)+2)*start B = π - ((B:ℝ)+1)*start B := by
    unfold start
    field_simp
    ring
  have h := (lengths (start_mem B)).1
  rw [ratio,hh,sin_pi_sub,div_self (sin_pos_of_pos_of_lt_pi h.1 h.2).ne']

theorem start_weight (B : ℕ) : weight B (start B) = 0 := by
  simp [weight,start_ratio]

theorem start_negative (B : ℕ) : score B (start B) < 0 := by
  have hk := start_mem B
  have hs := sin_pos_of_pos_of_lt_pi hk.1 (show start B < π by linarith [(lengths hk).2.2.2,pi_pos])
  have hc := cosine_pos hk
  have hi := inverse_pos hk
  rw [score,start_ratio,show bias 1 = 0 by norm_num [bias],zero_sub]
  exact neg_lt_zero.mpr (by positivity)

theorem deriv_negative (hB : 0 < B) : deriv (objective B) 0 < 0 := by
  have h := (derivative hB (start_mem B)).deriv
  rw [start_weight] at h
  rw [h]
  exact mul_neg_of_pos_of_neg (by positivity) (start_negative _)

theorem last_lengths (hB : 0 < B) :
    ((B:ℝ)+1)*finish B ∈ Ioo 0 π ∧ ((B:ℝ)+2)*finish B = π ∧ finish B ∈ Ioo 0 (π/2) := by
  have hp : 0 < finish B := by unfold finish; positivity
  have hh : ((B:ℝ)+2)*finish B = π := by unfold finish; field_simp
  have hb : (0:ℝ) < B := by positivity
  exact ⟨⟨by positivity,by nlinarith⟩,hh,⟨hp,by nlinarith⟩⟩

theorem finish_positive (hB : 0 < B) : score B (finish B) = 1 := by
  simp [score,bias,ratio,inverseSpeed,(last_lengths hB).2.1]

theorem score_continuous (hB : 0 < B) : ContinuousOn (score B) (Icc (start B) (finish B)) := by
  intro k hk
  have hp : 0 < k := (start_mem B).1.trans_le hk.1
  have hh : 0 < sin (((B:ℝ)+1)*k) ∧ 0 < cos k ∧ 0 < denom B k := by
    rcases hk.2.eq_or_lt with rfl|hl
    · obtain ⟨h1,h2,h3⟩ := last_lengths hB
      have hs := sin_pos_of_pos_of_lt_pi h1.1 h1.2
      refine ⟨hs,cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],h3.2⟩,?_⟩
      simp only [denom,h2,sin_pi,cos_pi,mul_zero,zero_sub,mul_neg_one,neg_mul,neg_neg]
      positivity
    have hm : k ∈ domain B := ⟨hp,hl⟩
    exact ⟨sin_pos_of_pos_of_lt_pi (lengths hm).1.1 (lengths hm).1.2,
      cosine_pos hm,denom_pos hm⟩
  obtain ⟨hs,hc,hd⟩ := hh
  have ha : ContinuousAt (denom B) k := by unfold denom; fun_prop
  unfold score bias ratio inverseSpeed
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch:=positivity)

theorem stationary_exists (hB : 0 < B) :
    ∃ k ∈ domain B, 0 < weight B k ∧ score B k = 0 := by
  have hh : start B < finish B := (start_mem B).2
  obtain ⟨k,⟨hk,hl⟩,he⟩ := intermediate_value_Icc hh.le (score_continuous hB)
    ⟨(start_negative B).le,by rw [finish_positive hB]; exact zero_le_one⟩
  have h1 := hk.lt_of_ne (fun h => (start_negative B).ne ((congrArg (score B) h).trans he))
  have h2 := hl.lt_of_ne (fun h => zero_ne_one
    (he.symm.trans ((congrArg (score B) h).trans (finish_positive hB))))
  have hm : k ∈ domain B := ⟨(start_mem B).1.trans h1,h2⟩
  exact ⟨k,hm,(start_weight B).symm.trans_lt (weight_mono hB (start_mem B) hm h1),he⟩

theorem right_higher (hB : 0 < B) (hk : k ∈ domain B) (hs : 0 ≤ score B k) {z : ℝ}
    (hz : weight B k < z) : objective B (weight B k) < objective B z := by
  have h := derivative hB hk
  have ht := (strict hB).deriv_lt_slope (mem_univ _) (mem_univ _) hz h.differentiableAt
  rw [h.deriv,slope_def_field,lt_div_iff₀ (sub_pos.mpr hz)] at ht
  exact sub_pos.mp (lt_of_le_of_lt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hs) (sub_pos.mpr hz).le) ht)

theorem left_higher (hB : 0 < B) (hk : k ∈ domain B) (hs : score B k ≤ 0) {z : ℝ}
    (hz : z < weight B k) : objective B (weight B k) < objective B z := by
  have h := derivative hB hk
  have ht := (strict hB).slope_lt_deriv (mem_univ _) (mem_univ _) hz h.differentiableAt
  rw [h.deriv,slope_def_field,div_lt_iff₀ (sub_pos.mpr hz)] at ht
  exact sub_neg.mp (ht.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs) (sub_pos.mpr hz).le))

theorem minimum (hB : 0 < B) (hk : k ∈ domain B) (hs : score B k = 0) :
    ∀ z ≠ weight B k, objective B (weight B k) < objective B z := by
  intro z hz
  rcases hz.lt_or_gt with h|h
  · exact left_higher hB hk hs.le h
  exact right_higher hB hk hs.ge h

theorem unique (hB : 0 < B) :
    ∃! k, k ∈ domain B ∧ score B k = 0 := by
  obtain ⟨k,hk,_,he⟩ := stationary_exists hB
  refine ⟨k,⟨hk,he⟩,?_⟩
  rintro t ⟨ht,hh⟩
  apply (weight_mono hB).injOn ht hk
  by_contra hn
  exact (minimum hB hk he _ hn).not_ge (minimum hB ht hh _ (Ne.symm hn)).le

end RenewableSelfRevision.Sparse.Residual
