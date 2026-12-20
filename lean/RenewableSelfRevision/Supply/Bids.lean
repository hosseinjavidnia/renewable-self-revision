import RenewableSelfRevision.Supply.Supremum

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set Real
open scoped Classical
variable {b u q v x z : ℝ}

def quote (b u q v z : ℝ) := (1-q+q/z)*((1-u)*b+u*max b (v*z))
def tight (b u q v z : ℝ) := (1-q+q/z)*((1-u)*b+u*v*z)

theorem tight_eq (b u q v : ℝ) (hz : 0 < z) :
    tight b u q v z = bid b u q v z⁻¹ := by
  rw [tight,bid_eq _ _ _ _ (inv_pos.mpr hz).ne',div_inv_eq_mul,←div_eq_mul_inv,mul_assoc u v z]

theorem quote_eq (u q : ℝ) (hb : 0 < b) (hv : 0 < v) (hz : 0 < z) (hx : z⁻¹ ≤ v/b) :
    quote b u q v z = bid b u q v z⁻¹ := by
  rw [←tight_eq _ _ _ _ hz,quote,tight,max_eq_right]
  · ring
  rw [←div_le_iff₀' hv,←inv_le_inv₀ hz (div_pos hb hv),inv_div] at *
  exact hx

theorem tight_min (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) :
    IsLeast (tight b u q v '' Ioc 0 1) (bid b u q v (now b u q v)) := by
  have hn : 1 ≤ now b u q v := le_max_left _ _
  refine ⟨⟨(now b u q v)⁻¹,⟨inv_pos.mpr (one_pos.trans_le hn),inv_le_one_of_one_le₀ hn⟩,
    by rw [tight_eq _ _ _ _ (inv_pos.mpr (one_pos.trans_le hn)),inv_inv]⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [tight_eq _ _ _ _ hz.1]
  apply (now_lub hb hu hq hv).2
  rintro _ ⟨M,rfl⟩
  exact (hard_test hb hu hq (hb.trans hv) ((one_le_inv₀ hz.1).mpr hz.2) M).le

theorem quote_min (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) :
    IsLeast (quote b u q v '' Ioc 0 1) (bid b u q v (best b u q v)) := by
  have h := best_mem hb u q hv
  have hp := one_pos.trans_le h.1
  have hv' := hb.trans hv
  refine ⟨⟨(best b u q v)⁻¹,⟨inv_pos.mpr hp,inv_le_one_of_one_le₀ h.1⟩,?_⟩,?_⟩
  · rw [quote_eq u q hb hv' (inv_pos.mpr hp) (by rw [inv_inv]; exact h.2),inv_inv]
  rintro _ ⟨z,hz,rfl⟩
  apply (best_lub hb hu hq hv).2
  rintro _ ⟨M,rfl⟩
  rcases le_total z⁻¹ (v/b) with hx|hx
  · rw [quote_eq u q hb hv' hz.1 hx]
    exact (stock_test hb hu hq hv ((one_le_inv₀ hz.1).mpr hz.2) hx M).le
  have hl := stock_test hb hu hq hv ((one_lt_div hb).mpr hv).le le_rfl M
  rw [boundary_bid hb hv'] at hl
  have h' : z ≤ b/v := by rw [←inv_le_inv₀ (div_pos hb hv') hz.1,inv_div]; exact hx
  rw [quote,max_eq_left ((le_div_iff₀' hv').mp h'),show (1-u)*b+u*b=b by ring]
  refine hl.le.trans ?_
  rw [add_mul]
  have hk := (le_div_iff₀' hv').mp h'
  rw [div_mul_eq_mul_div]
  exact add_le_add_left ((le_div_iff₀ hz.1).mpr (by nlinarith [hq.1])) _

end RenewableSelfRevision.Supply
