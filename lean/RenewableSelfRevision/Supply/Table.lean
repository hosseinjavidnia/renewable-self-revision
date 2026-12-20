import RenewableSelfRevision.Supply.Quadratic

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set Real
open scoped Classical
variable {b v : ℝ}

set_option maxHeartbeats 1400000

theorem bearing :
    demand 0.48 0.50 0.833568 ∈ Ioo (0.634575:ℝ) 0.634585 ∧
    one_factor 0.48 0.50 0.833568 0.60 ∈ Ioo (0.6060345:ℝ) 0.6060355 ∧
    ideal 0.48 0.50 0.833568 = 0.656784 ∧
    bid 0.48 0.50 0.60 0.833568 (best 0.48 0.50 0.60 0.833568) ∈
      Ioo (0.6559525:ℝ) 0.6559535 := by
  refine ⟨by norm_num [demand,ideal],?_,by norm_num [ideal],?_⟩
  · apply one_bounds <;> norm_num [traceSlot,disc]
  have h : center 0.48 0.50 0.60 0.833568 ∈ Set.Icc (1:ℝ) (0.833568/0.48) := by
    rw [Set.mem_Icc,center,Real.le_sqrt (by norm_num) (by norm_num [birth,debit]),
      Real.sqrt_le_iff]
    norm_num [birth,debit]
  rw [best,now,max_eq_right h.1,min_eq_right h.2,middle_formula (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),add_sq,sq_sqrt (by norm_num),sq_sqrt (by norm_num),mul_assoc 2,
      ←sqrt_mul (by norm_num)]
  norm_num
  constructor
  · have hh : (0.15494105:ℝ) < √((1-0.50)*0.48*(1-0.60)*(0.50*0.833568*0.60)) := by
      rw [lt_sqrt (by norm_num)]
      norm_num
    norm_num at hh
    linarith
  · have hh : √((1-0.50)*0.48*(1-0.60)*(0.50*0.833568*0.60)) < (0.15494155:ℝ) := by
      rw [sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    norm_num at hh
    linarith

theorem catalytic (hb : b ∈ Icc (0.40:ℝ) 0.42) (hv : v ∈ Icc (0.79:ℝ) 0.820) :
    demand b 0.5 v ∈ Ioo (0.652:ℝ) 0.673 ∧
    one_factor b 0.5 v 0.60 ∈ Ioo (0.537:ℝ) 0.562 ∧
    ideal b 0.5 v ∈ Icc (0.595:ℝ) 0.620 := by
  obtain ⟨h1,h2⟩ := hb
  obtain ⟨h3,h4⟩ := hv
  have ht : 0 < ideal b 0.5 v := by unfold ideal; linarith
  have hlo : (0.537:ℝ) < one_factor 0.40 0.5 0.79 0.60 :=
    (one_bounds (B:=0.6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [disc,traceSlot]) (by norm_num [disc,traceSlot]) (by norm_num [traceSlot])).1
  have hhi : one_factor 0.42 0.5 0.820 0.60 < (0.562:ℝ) :=
    (one_bounds (l:=0.5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [disc,traceSlot]) (by norm_num [disc,traceSlot]) (by norm_num [traceSlot])).2
  refine ⟨?_,⟨hlo.trans_le (one_increasing (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h1 h3),(one_increasing (by linarith) (by norm_num) (by norm_num)
    (by linarith) h2 h4).trans_lt hhi⟩,?_⟩
  · rw [Set.mem_Ioo,demand,lt_div_iff₀ ht,div_lt_iff₀ ht,ideal]
    constructor <;> linarith
  rw [Set.mem_Icc,ideal]
  constructor <;> linarith

theorem exchange (hb : b ∈ Icc (0.49:ℝ) 0.501) (hv : v ∈ Icc (0.91:ℝ) 0.951) :
    demand b 0.5 v ∈ Ioo (0.644:ℝ) 0.661 ∧
    one_factor b 0.5 v 0.60 ∈ Ioo (0.638:ℝ) 0.661 ∧
    ideal b 0.5 v ∈ Icc (0.700:ℝ) 0.726 := by
  obtain ⟨h1,h2⟩ := hb
  obtain ⟨h3,h4⟩ := hv
  have ht : 0 < ideal b 0.5 v := by unfold ideal; linarith
  have hlo : (0.638:ℝ) < one_factor 0.49 0.5 0.91 0.60 :=
    (one_bounds (B:=0.7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [disc,traceSlot]) (by norm_num [disc,traceSlot]) (by norm_num [traceSlot])).1
  have hhi : one_factor 0.501 0.5 0.951 0.60 < (0.661:ℝ) :=
    (one_bounds (l:=0.6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [disc,traceSlot]) (by norm_num [disc,traceSlot]) (by norm_num [traceSlot])).2
  refine ⟨?_,⟨hlo.trans_le (one_increasing (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h1 h3),(one_increasing (by linarith) (by norm_num) (by norm_num)
    (by linarith) h2 h4).trans_lt hhi⟩,?_⟩
  · rw [Set.mem_Ioo,demand,lt_div_iff₀ ht,div_lt_iff₀ ht,ideal]
    constructor <;> linarith
  rw [Set.mem_Icc,ideal]
  constructor <;> linarith

theorem high_rates :
    (0.995:ℝ)^2*0.79 = 0.78211975 ∧ (0.995:ℝ)^2*0.91 = 0.90092275 ∧
    (0.779:ℝ) < 0.78211975 ∧ (0.501:ℝ) < 0.90092275 ∧
    (0.820:ℝ)-0.995^2*0.79/4 < 0.625 ∧ (0.951:ℝ)-0.995^2*0.91/4 < 0.726 ∧
    (2:ℝ) < 1.091^8 ∧ (1.091:ℝ)*0.625 < 0.78211975 ∧
    (1.091:ℝ)*0.726 < 0.90092275 ∧
    (0.60:ℝ)*0.79 ≥ 0.42 ∧ (0.60:ℝ)*0.91 ≥ 0.501 ∧
    2*((0.82:ℝ)-0.79) ≤ 0.79-0.42 ∧ 2*((0.951:ℝ)-0.91) ≤ 0.91-0.501 := by
  norm_num

end RenewableSelfRevision.Supply
