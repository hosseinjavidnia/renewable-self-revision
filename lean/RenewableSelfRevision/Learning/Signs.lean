import RenewableSelfRevision.Learning.Gradient

open Set Topology Filter

noncomputable section

namespace RenewableSelfRevision.Learning

structure Urgent (p : Rates) : Prop where
  debit1 : 0 < p.b1
  debit2 : 0 < p.b2
  positive2 : 0 < p.r2
  slow : p.r2 < 6*p.h+3*p.d
  fast : 6*p.h+3*p.d < p.r1

def maxWork (p : Rates) := p.r1*p.b1+p.r2*p.b2 + 2*(2*p.h+p.d)

def withCap (p : Rates) (W : ℝ) : Rates := {p with W := W}

variable {p : Rates}

theorem urgency {q w : ℝ} (hb1 : 0 < p.b1) (hb2 : 0 < p.b2) (hq : 0 ≤ q)
    (hw : 1/2 < w) (hw' : w ≤ 1) (h0 : q < p.r2)
    (hs : p.r2+q < 6*p.h+3*p.d) (hf : 6*p.h+3*p.d < p.r1) :
    Urgent (switchRate p ((1-2*w)*q)) := by
  refine ⟨hb1, hb2, ?_, ?_, hf⟩ <;> simp only [switchRate] <;> nlinarith

theorem urgent_coefficients (hu : Urgent p) (hW : 0 ≤ p.W) :
    0 < decline p 0 ∧ decline p 0 ≤ maxWork p ∧ 0 < decline p 1 ∧
    decline p 2 < 0 ∧ 0 < decline p 3 := by
  have hh : 0 < 2*p.h+p.d := by linarith [hu.positive2, hu.slow]
  have hr : 0 < p.r1 := by linarith [hu.fast]
  have hw : 1 ≤ p.W+2 := by linarith
  have hpos : 0 < p.W+2 := by linarith
  have hp := hu.positive2
  have h1 := hu.debit1
  have h2 := hu.debit2
  have hc : (p.W+1)/(p.W+2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have he := div_le_self (show 0 ≤ p.r1*p.b1+p.r2*p.b2 by positivity) hw
  rw [show decline p 2 = 3*p.h+3*p.d/2-p.r1/2 by rfl,
    show decline p 3 = 3*p.h+3*p.d/2-p.r2/2 by rfl]
  norm_num [decline, maxWork]
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hu.fast, hu.slow]

def largeCap (p : Rates) : Prop :=
  0 ≤ p.W ∧ decline p 0 * p.b2 / (p.W+2) < decline p 3 / 2

theorem enough_capacity (hu : Urgent p) (hW : 0 ≤ p.W)
    (h : 2*maxWork p*p.b2 / decline p 3 < p.W+2) : largeCap p := by
  obtain ⟨_,ha,_,_,hd⟩ := urgent_coefficients hu hW
  constructor
  · exact hW
  rw [div_lt_iff₀ hd] at h
  rw [div_lt_iff₀ (by linarith : 0 < p.W+2)]
  linarith [mul_le_mul_of_nonneg_right ha hu.debit2.le]

theorem finite_capacity (hu : Urgent p) (reserve : ℝ) :
    ∃ n : ℕ, reserve < n ∧ ∀ W : ℝ, n ≤ W → largeCap (withCap p W) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max reserve (2*maxWork p*p.b2 / decline p 3))
  rw [max_lt_iff] at hn
  refine ⟨n,hn.1,fun W hW => enough_capacity ?_ ?_ ?_⟩
  · exact ⟨hu.debit1,hu.debit2,hu.positive2,hu.slow,hu.fast⟩
  · exact le_trans (Nat.cast_nonneg _) hW
  · change 2*maxWork p*p.b2 / decline p 3 < W+2
    linarith [hn.2]

theorem first_sign (hu : Urgent p) (hW : 0 ≤ p.W) : 0 < leadingGradient p 1 0 := by
  obtain ⟨hw,_,_,hd,_⟩ := urgent_coefficients hu hW
  rw [leadingGradient, measured_first_coefficient, max_eq_right hw.le,
    max_eq_left hd.le, zero_div, sub_zero]
  exact div_pos (mul_pos hw hu.debit1) (by linarith)

theorem second_sign (hu : Urgent p) (hW : largeCap p) {σ β : ℝ} (h : σ*β < 0) :
    0 < σ * leadingGradient p 0 β := by
  obtain ⟨hw,_,_,_,hd⟩ := urgent_coefficients hu hW.1
  rw [leadingGradient, measured_second_coefficient, max_eq_right hw.le,
    max_eq_right hd.le, ← mul_assoc]
  exact mul_pos_of_neg_of_neg h (sub_neg.mpr hW.2)

theorem fixed_signs (hu : Urgent p) (hW : largeCap p) :
    0 < leadingGradient p 1 0 ∧ leadingGradient p 0 1 < 0 := by
  exact ⟨first_sign hu hW.1, by simpa using
    (second_sign hu hW (σ := -1) (β := 1) (by norm_num))⟩

theorem mixed_signs (hu : Urgent p) (hW : largeCap p) {s w : ℝ}
    (hs : s = -1 ∨ s = 1) (hw : 1/2 < w) :
    0 < leadingGradient p 1 0 ∧ 0 < s * leadingGradient p 0 (-s*(2*w-1)) := by
  refine ⟨first_sign hu hW.1, second_sign hu hW ?_⟩
  rcases hs with rfl | rfl <;> linarith



def coarse (p : Rates) := shortfall (start p) (fun _ => -1)

theorem coarse_reversed (hb : 0 < p.b1)
    (h : 8*p.b1/3 < p.W+2) :
    gradient (coarse p) (sensitivity p 1 0) < 0 := by
  have hw : 0 < p.W+2 := by linarith
  have h1 : (p.W+1)/(p.W+2) ≤ 1 := (div_le_one hw).mpr (by linarith)
  have hc : coarse p 0 ≤ 2 := by
    change max 0 ((p.W+1)/(p.W+2) - -1) ≤ 2
    exact max_le (by norm_num) (by linarith)
  have hd : coarse p 2 = 3/2 := by
    change max 0 ((1:ℝ)/2 - -1) = 3/2
    norm_num
  rw [measured_first_coefficient, hd, sub_neg, div_lt_iff₀ hw]
  linarith [mul_le_mul_of_nonneg_right hc hb.le]

theorem uninformative_wrong_sign {B J : Fin 4 → ℝ → ℝ} (hr : leadingRows p 1 0 B J)
    (hb : 0 < p.b1) (h : 8*p.b1/3 < p.W+2) :
    ∀ᶠ t in 𝓝[>] 0, ∀ u > (0:ℝ),
      gradient (weights u (coarse p)) (fun i => J i t) < 0 := by
  have hh := (gradient_base_limit (q := coarse p) (J := J) (fun i => (hr i).2)).eventually
    (gt_mem_nhds (coarse_reversed hb h))
  filter_upwards [hh, self_mem_nhdsWithin] with t ht ht'
  intro u hu
  have hn := normalized_sign (q := coarse p) (J := fun i => J i t) (σ := -1) hu
    (shortfall_nonneg _ _)
  simp only [neg_one_mul, neg_pos] at hn
  exact hn.mpr (by simpa using (div_lt_iff₀ (show 0 < t from ht')).mp ht)

theorem signed_pair {B J K L : Fin 4 → ℝ → ℝ} {β σ : ℝ}
    (hu : Urgent p) (hW : largeCap p) (hσ : σ*β < 0)
    (hj : leadingRows p 1 0 B J) (hk : leadingRows p 0 β B K)
    (hw : ∀ i, ∀ᶠ t in 𝓝[>] 0, L i t ≤ B i t ∧ B i t - L i t ≤ t^2) :
    ∀ᶠ t in 𝓝[>] 0, ∀ u > (0:ℝ),
      0 < gradient (weights u (active p L t)) (fun i => J i t) ∧
      0 < σ * gradient (weights u (active p L t)) (fun i => K i t) := by
  have hL := fun i => square_width (hw i)
  have h1 := measured_sign (σ := 1) hj hL (by simpa using first_sign hu hW.1)
  have h2 := measured_sign hk hL (second_sign hu hW hσ)
  filter_upwards [h1,h2] with t ht ht'
  exact fun u hu' => ⟨by simpa using ht u hu', ht' u hu'⟩

theorem finite_uniform_window {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∀ᶠ t in 𝓝[>] 0, P i t) :
    ∃ t : ℚ, 0 < t ∧ ∀ u : ℝ, 0 < u → u ≤ t → ∀ i, P i u := by
  obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_all.mpr h)
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (show 0 < v from hv)
  exact ⟨t, by exact_mod_cast ht, fun u hu hu' => hs ⟨hu,hu'.trans_lt ht'⟩⟩

end RenewableSelfRevision.Learning

