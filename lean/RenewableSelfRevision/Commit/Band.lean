import RenewableSelfRevision.Commit.Axis
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor
namespace Axis
variable (B : Tank) {d m t : ℝ}

def weights_ok (w : Four) (u : ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∑ i,w i = u ∧ 0 < w 0 ∧ 0 < w 1 ∧ w 2 = 0 ∧ 0 < w 3

def tested (d m t e : ℝ) :=
  ∀ u ∈ Icc m 1, ∀ L : Four, accurate B d t L → let w := wgt B d u L
    weights_ok w u ∧ 4*e ≤ gradient w (one B d t) ∧
    gradient w (one B d t) + gradient w (two B d t) ≤ -(4*e)

theorem specification (hd : Urgent (plan B d)) (h : leadingGradient (plan B d) 1 1 < 0)
    (hm : 0 < m) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ e > (0:ℝ), tested B d m t e := by
  have hw : 0 ≤ (plan B d).W := Nat.cast_nonneg B.W
  obtain ⟨G,hg,h₁⟩ := strict_direction (arm B d 1 0) hd hw hm
    (σ:=1) (by rw [one_mul]; exact first_sign hd hw) (by norm_num)
  obtain ⟨H,hh,h₂⟩ := strict_direction (arm B d 1 1) hd hw hm
    (σ:=-1) (by rw [neg_one_mul]; exact neg_pos.mpr h) (by norm_num)
  obtain ⟨_,h₃⟩ := estimate (arm B d 1 0) hd hw
  filter_upwards [h₁,h₂,h₃,self_mem_nhdsWithin] with t ht hu hs ht'
  change 0 < t at ht'
  refine ⟨min G H*t/4,by positivity,?_⟩
  intro u hv L hl w
  have hx := ht u hv L hl
  have hy := hu u hv L hl
  rw [one_mul] at hx
  rw [neg_one_mul] at hy
  change G*t ≤ gradient w (one B d t) at hx
  change H*t ≤ -gradient w (fun i => physicalRow (arm B d 1 1) i t) at hy
  rw [added] at hy
  have ha := mul_le_mul_of_nonneg_right (min_le_left G H) ht'.le
  have hb := mul_le_mul_of_nonneg_right (min_le_right G H) ht'.le
  refine ⟨?_,by linarith,by linarith⟩
  let q := shortfall (start (plan B d)) L
  have hw' : 0 < u := hm.trans_le hv.1
  obtain ⟨h0,h1,h2,h3⟩ := (hs u L ⟨hw'.le,hv.2⟩ hl).2
  have hq : 0 < ∑ i,q i :=
    Finset.sum_pos' (fun i _ => shortfall_nonneg _ _ i) ⟨0,Finset.mem_univ _,h0⟩
  have hn (i : Fin 4) (hi : 0 < q i) : 0 < w i := div_pos (mul_pos hw' hi) hq
  have hz : w 2 = 0 := by
    change u*q 2/(∑ i,q i) = 0
    rw [show q 2 = 0 from h2,mul_zero,zero_div]
  exact ⟨fun i => div_nonneg (mul_nonneg hw'.le (shortfall_nonneg _ _ _)) hq.le,
    sum_weights u q hq,hn 0 h0,hn 1 h1,hz,hn 3 h3⟩

theorem finite {n : ℕ} (hn : 2000 ≤ n) (hd : d ∈ Ioo (0:ℝ) 1) (hm : 0 < m) :
    ∃ t e : ℚ, 0 < t ∧ 0 < e ∧ tested (tank n (by omega)) d m t e := by
  have he := specification (tank n (by omega)) (urgent _ hd) (sum_neg hn hd) hm
  obtain ⟨s,hs,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (show 0 < s from hs)
  obtain ⟨e,he,h⟩ := hh ⟨ht,ht'⟩
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn he
  refine ⟨t,r,by exact_mod_cast ht,by exact_mod_cast hr,?_⟩
  intro u hu L hl w
  obtain ⟨h0,h1,h2⟩ := h u hu L hl
  exact ⟨h0,by linarith,by linarith⟩

end Axis
end RenewableSelfRevision.Commit
