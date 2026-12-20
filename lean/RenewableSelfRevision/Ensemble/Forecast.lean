import RenewableSelfRevision.Ensemble.Measure
import RenewableSelfRevision.Ensemble.Slope

open Real Set Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Forecast

variable {b v d u r a z p t : ℝ}

theorem coefficient (hd : d ∈ Icc u r) (hu : 1/2 < u) (hr : r < 1)
    (h1 : a < 3.14159265358979323846^2*r*(1-r)/4)
    (h2 : 3.14159265358979323847^2*u*(1-u)/4 < z) :
    cost d ∈ Ioo a z := by
  obtain ⟨hl,hh⟩ := hd
  rw [cost,mul_assoc]
  have hs : 0 < d := by linarith
  have hp := sub_pos.mpr (hh.trans_lt hr)
  have hr' : 0 < r := by linarith
  constructor
  · rw [mul_assoc] at h1
    refine h1.trans_le ?_
    have he : r*(1-r) ≤ d*(1-d) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ d+r-1 by linarith)]
    have hf := sub_pos.mpr hr
    gcongr
    exact pi_gt_d20.le
  rw [mul_assoc] at h2
  refine lt_of_le_of_lt ?_ h2
  have he : d*(1-d) ≤ u*(1-u) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ d+u-1 by linarith)]
  gcongr
  exact pi_lt_d20.le

theorem slope (hd : d ∈ Icc u r) (hu : 0 < u) (hr : r < 1)
    (h1 : exp p < 4*(1-r)/r) (h2 : 4*(1-u)/u < exp t) :
    Profiles.exponent d 0.80 ∈ Ioo p t := by
  obtain ⟨hl,hh⟩ := hd
  have hs := hu.trans_le hl
  have hp := sub_pos.mpr (hh.trans_lt hr)
  have hr' := sub_pos.mpr hr
  rw [Profiles.exponent,show (1-d)*0.80/(d*(1-0.80)) = 4*(1-d)/d by ring,
    mem_Ioo,lt_log_iff_exp_lt (by positivity),log_lt_iff_lt_exp (by positivity)]
  exact ⟨h1.trans_le (div_le_div₀ (by positivity) (by linarith) hs hh),
    lt_of_le_of_lt (div_le_div₀ (by linarith) (by linarith) hu hl) h2⟩

theorem catalytic (hb : b ∈ Ioo (0.40:ℝ) 0.42) (hv : v ∈ Icc (0.79:ℝ) 0.820) :
    let d := demand b 0.5 v
    d ∈ Ioo (0.652:ℝ) 0.673 ∧ cost d ∈ Ioo (0.543:ℝ) 0.560 ∧
    Profiles.exponent d 0.80 ∈ Ioo (0.664:ℝ) 0.759 := by
  intro d
  have hd : d ∈ Icc (0.65289:ℝ) 0.67214 := by
    have hr : 0 < ideal b 0.5 v := by rw [ideal]; linarith [hb.1,hv.1]
    unfold d demand
    rw [mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr,ideal]
    constructor <;> linarith [hb.1,hb.2,hv.1,hv.2]
  refine ⟨by constructor <;> linarith [hd.1,hd.2],coefficient hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),slope hd (by norm_num) (by norm_num) ?_ ?_⟩
  · have he := (abs_le.mp (exp_bound (x:=0.664) (by norm_num) (n:=6) (by norm_num))).2
    norm_num [Finset.sum_range_succ,Nat.factorial] at he ⊢
    linarith
  have he := (abs_le.mp (exp_bound (x:=0.759) (by norm_num) (n:=6) (by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at he ⊢
  linarith

theorem exchange (hb : b ∈ Ioo (0.49:ℝ) 0.501) (hv : v ∈ Icc (0.91:ℝ) 0.951) :
    let d := demand b 0.5 v
    d ∈ Ioo (0.644:ℝ) 0.661 ∧ cost d ∈ Ioo (0.552:ℝ) 0.566 ∧
    Profiles.exponent d 0.80 ∈ Ioo (0.718:ℝ) 0.794 := by
  intro d
  have hd : d ∈ Icc (0.64493:ℝ) 0.65996 := by
    have hr : 0 < ideal b 0.5 v := by rw [ideal]; linarith [hb.1,hv.1]
    unfold d demand
    rw [mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr,ideal]
    constructor <;> linarith [hb.1,hb.2,hv.1,hv.2]
  refine ⟨by constructor <;> linarith [hd.1,hd.2],coefficient hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),slope hd (by norm_num) (by norm_num) ?_ ?_⟩
  · have he := (abs_le.mp (exp_bound (x:=0.718) (by norm_num) (n:=6) (by norm_num))).2
    norm_num [Finset.sum_range_succ,Nat.factorial] at he ⊢
    linarith
  have he := (abs_le.mp (exp_bound (x:=0.794) (by norm_num) (n:=6) (by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at he ⊢
  linarith

set_option maxHeartbeats 600000 in
theorem bearing : Stationary.d ∈ Ioo (0.634575:ℝ) 0.634585 ∧
    cost Stationary.d ∈ Ioo (0.572155:ℝ) 0.572165 ∧
    Profiles.exponent Stationary.d 0.80 ∈ Ioo (0.834365:ℝ) 0.834375 := by
  have hd : Stationary.d ∈ Icc (0.634583059:ℝ) 0.634583060 := by norm_num [Stationary.d]
  refine ⟨by constructor <;> linarith [hd.1,hd.2],coefficient hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),slope hd (by norm_num) (by norm_num) ?_ ?_⟩
  · have he := (abs_le.mp (exp_bound (x:=0.834365) (by norm_num) (n:=11) (by norm_num))).2
    norm_num [Finset.sum_range_succ,Nat.factorial] at he ⊢
    linarith
  have he := (abs_le.mp (exp_bound (x:=0.834375) (by norm_num) (n:=10) (by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at he ⊢
  linarith

end RenewableSelfRevision.Ensemble.Forecast
