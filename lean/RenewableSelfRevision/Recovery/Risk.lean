import RenewableSelfRevision.Recovery.Episodes
import RenewableSelfRevision.Hardware.Price
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Design
open Pace
variable {η u z : ℝ} {M H : ℕ}

structure Risk (H M : ℕ) (η ε e α : ℝ) : Prop where
  inside : e ∈ Ioo (0:ℝ) ε
  amount : e ∈ Ioc (0:ℝ) 0.0000001
  finite : Horizon.small H e
  level : α ∈ Ioc (0:ℝ) (e/32)
  calls : 8*(M+1:ℝ)*α ≤ Spending.allot e η
  total : (H:ℝ)*8*(M+1:ℝ)*α < η/8
  geometric : η/4+(8*(M+1:ℝ)*α)/(1-Spending.cap e) ≤ η/2

theorem allocation (H M : ℕ) (hη : 0 < η) (he : 0 < ε) :
    ∃ e α, Risk H M η ε e α := by
  obtain ⟨e,hi,hu,ht⟩ := Horizon.exists_tol H he
  have hh : 0 < 1-Spending.cap e := by unfold Spending.cap;linarith [hi.1]
  have hb : 0 < Spending.allot e η := by unfold Spending.allot;have h := hi.1;positivity
  let s := Spending.finite (Spending.allot e η) η H
  let α := s/(8*(M+1:ℝ))
  have hs : 0 < s ∧ s ≤ Spending.allot e η ∧ (H:ℝ)*s < η/8 := Spending.finite_share hb hη H
  have hv : 8*(M+1:ℝ)*α = s := by unfold α;field_simp
  have hf : s/(1-Spending.cap e) ≤ η/4 := (div_le_iff₀ hh).mpr
    (hs.2.1.trans ((min_le_left ..).trans_eq (by ring)))
  have ha : α ≤ s := div_le_self hs.1.le (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  refine ⟨e,α,hi,hu,ht,⟨div_pos hs.1 (by positivity),?_⟩,hv.trans_le hs.2.1,?_,?_⟩
  · exact ha.trans (hs.2.1.trans (min_le_right ..))
  · rw [mul_assoc,mul_assoc,←mul_assoc (8:ℝ),hv]
    exact hs.2.2
  rw [hv];linarith

theorem divided (H M : ℕ) (hη : 0 < η) (he : 0 < ε) :
    ∃ η' e α, η' ∈ Ioo (0:ℝ) 0.001 ∧ η'+η' < η ∧
    Risk H M η' ε e α ∧
    ∃ l : ℕ, (0.51:ℝ)^l < 0.001 := by
  obtain ⟨η',h,h'⟩ := exists_between (lt_min (half_pos hη) (by norm_num : (0:ℝ) < 0.001))
  obtain ⟨e,α,hh⟩ := allocation H M h he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h'
  refine ⟨η',e,α,⟨h,h₂⟩,by linarith,hh,?_⟩
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.51)
    (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001))).exists

end Design
end Tape
end RenewableSelfRevision.Recovery
