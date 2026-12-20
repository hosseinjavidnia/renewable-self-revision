import RenewableSelfRevision.PeriodAudit.Half
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

def regular (U : M) := (∀ i j, 0 ≤ U i j) ∧ (∀ i, 0 < U i i) ∧ 0 < U.det
def strict (U : M) := (∀ i j, 0 < U i j) ∧ 0 < U.det

theorem regular.mul {U W : M} (h : regular U) (g : regular W) :
    regular (U * W) := by
  refine ⟨fun i j => ?_,fun i => ?_,by rw [Matrix.det_mul]; exact mul_pos h.2.2 g.2.2⟩
  · rw [mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h.1 i k) (g.1 k j)
  rw [mul_apply]
  exact (mul_pos (h.2.1 i) (g.2.1 i)).trans_le
    (Finset.single_le_sum (fun k _ => mul_nonneg (h.1 i k) (g.1 k i)) (Finset.mem_univ _))
theorem strict.mul {U W : M} (h : strict U) (g : strict W) : strict (U * W) := by
  refine ⟨fun i j => ?_,by rw [Matrix.det_mul]; exact mul_pos h.2 g.2⟩
  rw [mul_apply,Fin.sum_univ_two]
  exact add_pos (mul_pos (h.1 _ _) (g.1 _ _)) (mul_pos (h.1 _ _) (g.1 _ _))

namespace Driver
variable {d : Driver} {t : ℝ}

theorem det (h : d.permitted) (t : ℝ) :
    (d.time t).det = exp (d.k*t)^2 := by
  have hr := h.2.2
  have hx : cosh (d.rad*t)^2 - (d.h / d.rad * sinh (d.rad*t))^2 -
      (d.q / d.rad * sinh (d.rad*t)) * (d.p / d.rad * sinh (d.rad*t)) = 1 := by
    rw [cosh_sq]
    field_simp
    linarith [congrArg (fun z => z * sinh (d.rad*t)^2) (rad_sq h)]
  rw [time,det_smul,Fintype.card_fin]
  simp [det_fin_two]
  linarith

theorem diag (h : d.permitted) (t : ℝ) :
    ∀ i, 0 < d.time t i i := by
  have hr := h.2.2
  let c := cosh (d.rad*t)
  let x := d.h/d.rad*sinh (d.rad*t)
  have hc : 0 < c := cosh_pos _
  have hx : x^2 < c^2 := by
    dsimp [c,x]
    rw [cosh_sq]
    field_simp
    nlinarith [rad_sq h, mul_nonneg (mul_nonneg h.2.1 h.1) (sq_nonneg (sinh (d.rad*t)))]
  have he := sq_lt_sq.mp hx
  rw [abs_of_pos hc,abs_lt] at he
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact mul_pos (exp_pos _) (show 0 < c+x by linarith [he.1])
  exact mul_pos (exp_pos _) (sub_pos.mpr he.2)

theorem interior (h : d.positive) (ht : 0 < t) : strict (d.time t) := by
  have ha := allowed h
  have hx := sinh_pos_iff.mpr (mul_pos ha.2.2 ht)
  refine ⟨fun i j => ?_,by rw [det ha]; positivity⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact diag ha t 0
  · exact mul_pos (exp_pos _) (mul_pos (div_pos h.2 ha.2.2) hx)
  · exact mul_pos (exp_pos _) (mul_pos (div_pos h.1 ha.2.2) hx)
  exact diag ha t 1

theorem regular_time (h : d.permitted) (ht : 0 ≤ t) : regular (d.time t) := by
  have hx := sinh_nonneg_iff.mpr (mul_nonneg h.2.2.le ht)
  refine ⟨fun i j => ?_,diag h t,by rw [det h]; positivity⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact (diag h t 0).le
  · exact mul_nonneg (exp_pos _).le (mul_nonneg (div_nonneg h.2.1 h.2.2.le) hx)
  · exact mul_nonneg (exp_pos _).le (mul_nonneg (div_nonneg h.1 h.2.2.le) hx)
  exact (diag h t 1).le
end Driver

end RenewableSelfRevision.PeriodAudit
