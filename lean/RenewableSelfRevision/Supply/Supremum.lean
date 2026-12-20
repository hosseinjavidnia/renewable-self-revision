import RenewableSelfRevision.Supply.Limited

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set Real
open scoped Classical
variable {b u q v x r : ℝ} {M : ℕ}

theorem limiting {f : ℕ → ℝ} (hu : ∀ M, f M < r)
    (hl : ∃ c : ℝ, ∀ M : ℕ, ∃ N, r - c/((M:ℝ)+1) ≤ f N) :
    IsLUB (range f) r := by
  obtain ⟨c,hc⟩ := hl
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (hu n).le
  intro t ht
  by_contra! h
  obtain ⟨M,hM⟩ := exists_nat_gt (c/(r-t))
  obtain ⟨N,hN⟩ := hc M
  have hh : c/((M:ℝ)+1) < r-t := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr h)).mp (lt_trans hM (lt_add_one _))
  linarith [ht (mem_range_self N)]

def center (b u q v : ℝ) := √(debit u q v / birth b u q)
def now (b u q v : ℝ) := max 1 (center b u q v)
def best (b u q v : ℝ) := min (v/b) (now b u q v)

theorem center_eq (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) : debit u q v = birth b u q * center b u q v ^ 2 := by
  have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  have hd : 0 < debit u q v := mul_pos (mul_pos hu.1 hv) (sub_pos.mpr hq.2)
  rw [center,sq_sqrt (div_pos hd ha).le,mul_div_cancel₀ _ ha.ne']

theorem inner_lower (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) :
    ∃ c : ℝ, ∀ M : ℕ,
    bid b u q v (now b u q v) - c/((M:ℝ)+1) ≤ rho (hard b u q v M) ∧
    bid b u q v (now b u q v) - c/((M:ℝ)+1) ≤ rho (stock b u q v (M+1)) := by
  have he := center_eq hb hu hq hv
  rcases le_total (center b u q v) 1 with hl|hh
  · rw [now,max_eq_left hl]
    have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
    have hc : 0 ≤ center b u q v := sqrt_nonneg _
    have hd : debit u q v ≤ birth b u q := by
      rw [he]
      exact mul_le_of_le_one_right ha.le (by nlinarith)
    exact ⟨_,high_bid hb hu hq hv hd⟩
  rw [now,max_eq_right hh]
  exact ⟨_,middle_bid hb hu hq hv (one_pos.trans_le hh) he⟩

theorem now_lub (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) :
    IsLUB (range fun M => rho (hard b u q v M)) (bid b u q v (now b u q v)) := by
  have hv' := hb.trans hv
  obtain ⟨c,hc⟩ := inner_lower hb hu hq hv'
  exact limiting (hard_test hb hu hq hv' (le_max_left _ _)) ⟨c,fun M => ⟨M,(hc M).1⟩⟩

theorem best_mem (hb : 0 < b) (u q : ℝ) (hv : b < v) :
    best b u q v ∈ Icc 1 (v/b) :=
  ⟨le_min ((one_lt_div hb).mpr hv).le (le_max_left _ _),min_le_left _ _⟩

theorem best_lub (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) :
    IsLUB (range fun M => rho (stock b u q v M)) (bid b u q v (best b u q v)) := by
  have ht := best_mem hb u q hv
  apply limiting (stock_test hb hu hq hv ht.1 ht.2)
  have hv' := hb.trans hv
  rcases le_total (now b u q v) (v/b) with hl|hh
  · obtain ⟨c,hc⟩ := inner_lower hb hu hq hv'
    rw [best,min_eq_right hl]
    exact ⟨c,fun M => ⟨M+1,(hc M).2⟩⟩
  rw [best,min_eq_left hh]
  have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  have hc : v/b ≤ center b u q v := (le_max_iff.mp hh).resolve_left ((one_lt_div hb).mpr hv).not_ge
  have hd : birth b u q * (v/b)^2 ≤ debit u q v := by
    rw [center_eq hb hu hq hv']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos hv' hb).le hc 2) ha.le
  exact ⟨q*v,fun M => ⟨M,low_bid hb hu hq hv' hd M⟩⟩

end RenewableSelfRevision.Supply
