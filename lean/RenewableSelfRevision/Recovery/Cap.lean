import RenewableSelfRevision.Recovery.Plan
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

open Sizing

def cost (base price d K : ℕ) := base + price*(1+bits ((tank K).W+1))^d

theorem space (base price d a : ℕ) :
    ∃ K : ℕ, a < K ∧ cost base price d K < K.sqrt ∧
      cost base price d K + K.sqrt < K ∧
      25*K < (tank K).W ∧ 17 ≤ K := by
  obtain ⟨K,hk,hw⟩ := choose (a+30) ((base+price+1)^2) (d*2)
  let t := (1+bits ((tank K).W+1))^d
  have ht : 1 ≤ t := one_le_pow₀ (by omega)
  rw [pow_mul,←mul_pow] at hk
  have hl : a+30 < K := by omega
  have hh : cost base price d K < K.sqrt := by
    apply Nat.le_sqrt'.mpr
    have hu : cost base price d K + 1 ≤ (base+price+1)*t := by
      change base + price*t + 1 ≤ _
      nlinarith
    exact (Nat.pow_le_pow_left hu 2).trans ((Nat.le_add_left _ _).trans hk.le)
  have he : 4 < K.sqrt := Nat.le_sqrt.mpr (by omega)
  have hz : K.sqrt + K.sqrt < K := by nlinarith [Nat.sqrt_le K]
  exact ⟨K,by omega,hh,by omega,hw,by omega⟩

namespace Calendar

variable (c : Calendar H M η ε τ u)

theorem private_cost (hz : 0 < z) (hu : 0 < u) (base : ℕ → ℕ) (price d a : ℕ) :
    let t := (1:ℝ)/(c.v:ℝ)^2
    let gap := min (0.0001*t*u) (0.049*(c.e/128)*u)
    let w := min (gap/10) (deriv (Exchange.cover c.study.m 1 1 10) 0)
    ∃ l K : ℕ, 0 < l ∧ 0 < w ∧ radius c.level l < min w z ∧
      a < K ∧ cost (base l) price d K < K.sqrt ∧ cost (base l) price d K + K.sqrt < K ∧
      25*K < (tank K).W ∧ 17 ≤ K ∧ Exchange.capacity K ≤ (tank K).W ∧
      10*((tank K).a+(tank K).b+K) ≤ (tank K).W+2 ∧
      (tank K).a+(tank K).b+2*K ≤ (tank K).W := by
  intro t gap w
  have hv : 0 < t := c.window.1
  have he := c.study.he
  have hg : 0 < gap := by have hp := he.1;unfold gap;positivity
  have h := (Stage.clocks he c.study.ht c.study.hm c.study.dose).2.2.2.2.2 1 ⟨zero_le_one,le_rfl⟩
  have hw : 0 < w := lt_min (by positivity) (by linarith [h.2.2])
  have ha := c.risk.level
  have hα : c.level ≤ 1 := by linarith [ha.2,he.2]
  obtain ⟨l,hl,hr⟩ := ((eventually_gt_atTop 0).and
    ((radius_tends ha.1 hα).eventually (gt_mem_nhds (lt_min hw hz)))).exists
  obtain ⟨K,hK,h₁,h₂,h₃,h₄⟩ := space (base l) price d a
  exact ⟨l,K,hl,hw,hr,hK,h₁,h₂,h₃,h₄,(spanning K (d:=0) (p:=1)
    (by constructor <;>norm_num) (by constructor <;>norm_num)).2⟩

end Calendar
end Design
end Tape
end RenewableSelfRevision.Recovery
