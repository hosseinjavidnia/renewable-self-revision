import RenewableSelfRevision.Recovery.Cap
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Initial
open RenewableSelfRevision.Commit Pace
variable (h : Setup n ε α τ)

def f : Plant → ℝ → ℝ
  | .catalyst, x => panel .catalyst h.m * race (50+x)
  | .exchange, x => Exchange.cover h.m 1 1 10 x

def cut : Plant → ℝ
  | .catalyst => 0
  | .exchange => exp (-2*(1+1))*f h .exchange 0

theorem entry (i : Plant) : f h i 0 = stable i (panel i h.m) := by
  cases i <;>simp [f,stable,panel]

theorem range (i : Plant) :
    f h i 0 ∈ Ioo (0.97:ℝ) 1 ∧ cut h i ∈ Ico (0:ℝ) 0.12 ∧
    0 < deriv (f h i) 0 ∧ HasDerivAt (f h i) (deriv (f h i) 0) 0 := by
  have hh : 0.97 < f h i 0 := by
    rw [entry]
    exact (limits (h.live i).1).elim And.left (fun h => by rw [h];norm_num)
  cases i with
  | catalyst =>
    let C := panel .catalyst h.m
    have hc : 0 < C := by unfold C panel;positivity
    have hu : f h .catalyst 0 < 1 := by
      rw [entry,stable]
      have hp : panel .catalyst h.m ≤ 1 := (h.live .catalyst).1.2
      exact (mul_le_of_le_one_left (by linarith [paired.2.2.2.2]) hp).trans_lt
        ((race_bounds (j:=50) (by norm_num)).2.trans (by norm_num))
    obtain ⟨v,hv,hd⟩ := Learning.protected_row (k:=50) (h:=1) (t:=2) (C:=C) (by norm_num) (by norm_num)
      (by norm_num) hc
    have ha := hd.comp_of_eq 0 ((hasDerivAt_id' 0).const_add (50:ℝ)) (by simp)
    have hb : HasDerivAt (f h .catalyst) (v/2) 0 := by
      convert (ha.add_const 1).div_const 2 using 1
      · funext x
        simp [f,race,C];ring
      simp
    rw [hb.deriv]
    exact ⟨⟨hh,hu⟩,⟨le_rfl,by norm_num [cut]⟩,by positivity,hb⟩
  | exchange =>
    have hp : 0 < h.m := h.hm
    have hu : f h .exchange 0 < 1 :=
      (Exchange.factor_mem (by positivity) (by norm_num) (by norm_num) (by norm_num)).2
    have hd := Exchange.cover_derivative h.m 1 1 10 0
    have hh' : 0 < deriv (f h .exchange) 0 :=
      by change 0 < deriv (Exchange.cover h.m 1 1 10) 0
         rw [hd.deriv]
         have hx : 0 < Exchange.cover h.m 1 1 10 0 :=
           lt_trans (by norm_num) hh
         positivity
    have hx : 0 < f h .exchange 0 := by linarith
    have ht : exp (-2*(1+1)) < 0.12 := by
      have ha := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : (4:ℕ) ≠ 0)
      rw [←exp_nat_mul] at ha
      norm_num at ha
      rw [show (-2:ℝ)*(1+1) = -(4:ℝ) by norm_num,exp_neg,inv_eq_one_div,div_lt_iff₀ (exp_pos _)]
      linarith
    exact ⟨⟨hh,hu⟩,⟨mul_nonneg (exp_pos _).le hx.le,
      (mul_le_of_le_one_right (exp_pos _).le hu.le).trans_lt ht⟩,hh',
      (hd.differentiableAt.hasDerivAt)⟩

end Initial
end Tape
end RenewableSelfRevision.Recovery
