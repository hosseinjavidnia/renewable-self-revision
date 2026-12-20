import RenewableSelfRevision.Formation.Monotone

open Real Set Finset Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation.Greedy
variable {S : Type*} (g : Greedy S)

theorem one (q : ℝ) :
    g.run q 1 false = g.b • (1 : S → ℝ) ∧
    g.run q 1 true = ((1-g.u)*g.b) • (1 : S → ℝ) + g.u • g.P 1 := by
  have he : blend q (g.run q 0) = 1 := by
    rw [run,blend,← add_smul,sub_add_cancel,one_smul]
  rw [run,next,next,he]
  exact ⟨rfl,rfl⟩

theorem two (q t : ℝ) (i : S) :
    g.run t 2 true i - g.run q 2 true i =
      (t-q) * g.u^2 * (g.P (g.P 1) i - g.b * g.P 1 i) := by
  change g.next t (g.run t 1) true i - g.next q (g.run q 1) true i = _
  simp only [next,blend,(g.one q).1,(g.one q).2,
    (g.one t).1,(g.one t).2,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem strict {q t : ℝ} (hd : q < t) (i : S) :
    (t-q)*g.u^2*g.l*(g.l-g.b) ≤ g.run t 2 true i - g.run q 2 true i := by
  rw [g.two q t i,mul_assoc ((t-q)*_)]
  have he := g.mono (show g.l • (1:S → ℝ) ≤ g.P 1 by
    intro x; simpa using g.live x) i
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at he
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hd.le) (sq_nonneg _))
  linarith [mul_le_mul_of_nonneg_right (g.live i) (sub_nonneg.mpr g.hl.le)]

theorem tenure {ξ q t : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : q < t) (hξ : ξ ∈ Ico (0:ℝ) 1) (i : S)
    (hc : ∀ a ∈ Icc (0:ℝ) 1, ∀ n : ℕ, g.run a n true i ∈ Icc (0:ℝ) 1) :
    (t-q)*(ξ^2*g.u^2*g.l*(g.l-g.b)) ≤
      (∑' n : ℕ, ξ^n*g.run t n true i) - ∑' n : ℕ, ξ^n*g.run q n true i := by
  have hu := Cohort.finite hξ (hc t ht)
  have hl := Cohort.finite hξ (hc q hq)
  rw [← hu.tsum_sub hl]
  refine le_trans ?_ ((hu.sub hl).le_tsum 2 fun n _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (g.increasing hq ht hd.le n true i) (pow_nonneg hξ.1 _)))
  linarith [mul_le_mul_of_nonneg_left (g.strict hd i) (sq_nonneg ξ)]

end RenewableSelfRevision.Formation.Greedy
