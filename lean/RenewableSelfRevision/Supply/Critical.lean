import RenewableSelfRevision.Supply.Bids

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set Real
open scoped Classical
variable {b u q v x z : ℝ}

theorem demand_gt (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hv : b < v) :
    u < demand b u v ∧ demand b u v < 1 := by
  have hi : 0 < ideal b u v := hb.trans (profitable hu.1 hv)
  rw [demand,lt_div_iff₀ hi,div_lt_one hi,ideal]
  constructor
  · linarith [mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) (sub_pos.mpr hv)]
  linarith [mul_pos (sub_pos.mpr hu.2) hb]

theorem critical (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) :
    (bid b u q v (best b u q v) = ideal b u v ↔ demand b u v ≤ q) ∧
    (bid b u q v (now b u q v) = ideal b u v ↔ demand b u v ≤ q) := by
  have hi : 0 < ideal b u v := hb.trans (profitable hu.1 hv)
  have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  rcases le_or_gt (demand b u v) q with hd|hd
  · have hh : debit u q v ≤ birth b u q := by
      rw [demand,div_le_iff₀ hi,ideal] at hd
      unfold debit birth
      linarith
    have hc : center b u q v ≤ 1 := by
      rw [center]
      exact sqrt_le_one.mpr ((div_le_one ha).mpr hh)
    have h1 : bid b u q v 1 = ideal b u v := by simp [bid_eq _ _ _ _ one_ne_zero,ideal]
    simp [hd,best,now,max_eq_left hc,min_eq_right ((one_lt_div hb).mpr hv).le,h1]
  obtain ⟨r,_,hr,hu'⟩ := stock_shortage hb hu hq hv hd
  have hl : bid b u q v (best b u q v) < ideal b u v :=
    (show bid b u q v (best b u q v) ≤ r from
      (best_lub hb hu hq hv).2 (by rintro _ ⟨i,rfl⟩; exact hu' i)).trans_lt hr
  have h := best_mem hb u q hv
  have h' := (one_pos.trans_le h.1)
  have hh : bid b u q v (now b u q v) ≤ bid b u q v (best b u q v) :=
    (tight_min hb hu hq hv).2 ⟨_,⟨inv_pos.mpr h',inv_le_one_of_one_le₀ h.1⟩,
      by rw [tight_eq _ _ _ _ (inv_pos.mpr h'),inv_inv]⟩
  simp [hd.not_ge,hl.ne,(hh.trans_lt hl).ne]

def low (b u v : ℝ) := u*b/((1-u)*v+u*b)

theorem low_iff (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) :
    q < low b u v ↔ v/b < center b u q v := by
  have hv' := hb.trans hv
  have h := add_pos (mul_pos (sub_pos.mpr hu.2) hv') (mul_pos hu.1 hb)
  have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  rw [low,lt_div_iff₀ h,center,lt_sqrt (div_pos hv' hb).le,lt_div_iff₀ ha,birth,debit]
  field_simp
  constructor <;> intro k <;> linarith

theorem difference (b u q v : ℝ) {x y : ℝ} (hx : 0 < x)
    (hd : debit u q v = birth b u q*y^2) :
    bid b u q v x - bid b u q v y = birth b u q * (x-y)^2/x := by
  rw [bid,bid,hd]
  field_simp
  ring

theorem immediate_gap (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) :
    bid b u q v (now b u q v) < bid b u q v (best b u q v) ↔ q < low b u v := by
  rw [low_iff hb hu hq hv]
  have hl := (one_lt_div hb).mpr hv
  rcases lt_or_ge (v/b) (center b u q v) with hh|hh
  · rw [best,now,max_eq_right (hl.trans hh).le,min_eq_left hh.le]
    refine iff_of_true ?_ hh
    apply sub_pos.mp
    rw [difference _ _ _ _ (one_pos.trans hl)
      (center_eq hb hu hq (hb.trans hv))]
    have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
    exact div_pos (mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hh.ne))) (one_pos.trans hl)
  have hn : now b u q v ≤ v/b := max_le hl.le hh
  simp [best,min_eq_right hn,hh.not_gt]

end RenewableSelfRevision.Supply
