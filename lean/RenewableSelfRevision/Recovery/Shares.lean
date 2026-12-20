import RenewableSelfRevision.Recovery.Segments
import RenewableSelfRevision.JointLearning.Nulls
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Spending
variable {η s x b : ℝ}

def tolerance (e : ℝ) := min (e/2) 0.0000001
def cap (e : ℝ) := 1-e/256
def allot (e η : ℝ) := min (η*(1-cap e)/4) (e/32)
def finite (b η : ℝ) (r : ℕ) := min b (η/(8*(r+1)))

theorem plan (he : 0 < ε) (hh : 0 < η) :
    let e := tolerance ε
    let s := cap e
    let b := allot e η
    0 < e ∧ e < ε ∧ e ≤ 0.0000001 ∧ s ∈ Ioo (0:ℝ) 1 ∧
    exp (-(e/128)) < s ∧ 0 < b ∧ b ≤ e/32 ∧ η/4+b/(1-s) ≤ η/2 ∧
    (∀ x ∈ Ioo (e/128) (e/64), 1-e/64 < exp (-x) ∧ exp (-x) < s) := by
  intro e s b
  have hl : 0 < e := by unfold e tolerance;positivity
  have hu : e ≤ 0.0000001 := min_le_right ..
  have h₁ : 0 < s := by unfold s cap;linarith
  have h₂ : s < 1 := by unfold s cap;linarith
  have h₃ : exp (-(e/128)) < s := by
    rw [exp_neg, inv_eq_one_div,div_lt_iff₀ (exp_pos _)]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) h₁.le)
    unfold s cap
    nlinarith
  have hk := sub_pos.mpr h₂
  have ht : 0 < b := lt_min (div_pos (mul_pos hh hk) (by norm_num)) (by positivity)
  have hc : b/(1-s) ≤ η/4 := (div_le_iff₀ hk).mpr
    ((min_le_left ..).trans_eq (by ring))
  refine ⟨hl,lt_of_le_of_lt (min_le_left ..) (by linarith),hu,⟨h₁,h₂⟩,
    h₃,ht,min_le_right ..,by linarith,?_⟩
  intro y hy
  exact ⟨by linarith [hy.2,add_one_le_exp (-y)],
    (exp_lt_exp.mpr (neg_lt_neg hy.1)).trans h₃⟩

theorem finite_share (hb : 0 < b) (hh : 0 < η) (r : ℕ) :
    0 < finite b η r ∧ finite b η r ≤ b ∧ (r:ℝ)*finite b η r < η/8 := by
  have hu := mul_le_mul_of_nonneg_left (show finite b η r ≤ η/(8*(r+1))
    from min_le_right ..) (Nat.cast_nonneg r)
  refine ⟨by unfold finite;positivity,min_le_left ..,hu.trans_lt ?_⟩
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

theorem geometric (hs : s ∈ Ioo (0:ℝ) 1) :
    HasSum (fun i : ℕ => b*s^i) (b/(1-s)) := by
  simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hs.1.le hs.2).mul_left b

theorem all_calls [IsProbabilityMeasure μ] {I : Set Ω} {R D : ℕ → Set Ω}
    (hs : s ∈ Ioo (0:ℝ) 1) (hb : 0 < b) (hi : μ.real I ≤ η/4)
    (hr : ∀ i, μ.real (R (i+1)) ≤ s*μ.real (R i))
    (hf : ∀ i, μ.real (D i) ≤ b*μ.real (R i)) :
    μ.real (I ∪ ⋃ i, D i) ≤ η/4+b/(1-s) :=
  (measureReal_union_le ..).trans (add_le_add hi
    (JointLearning.coverage hb.le ⟨hs.1.le,hs.2⟩ hr hf))

end Spending
end RenewableSelfRevision.Recovery
