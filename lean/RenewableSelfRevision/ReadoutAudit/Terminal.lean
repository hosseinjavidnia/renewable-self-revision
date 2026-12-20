import RenewableSelfRevision.ReadoutAudit.Pocket

open Finset Filter Topology RenewableSelfRevision.Ensemble RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

/- Potential mass is taken before the obligatory terminal race. Each
successful branch may be refined by its observed successor, receipt and
stock, splitting its potential mass with the same conditional proportions.
The exceptional part allows arbitrary changes of terminal behavior. -/
def highTip : Plant → ℝ
  | .catalyst => 0.819
  | .exchange => 0.95

def lowTip : Plant → ℝ
  | .catalyst => 0.001
  | .exchange => 0.05

variable {I A : Type*} [Fintype A]

structure RaceRows (P : Marked I A) (stock : I → Bool) (x : Plant) where
  pre : I → A → ℝ
  noise : I → A → ℝ
  old : I → A → Bool
  change : I → A → Bool
  nn : ∀ i j, 0 ≤ pre i j
  extra : ∀ i j, 0 ≤ noise i j
  draws : ∀ i b, ∑ j, (if old i j = b then pre i j else 0) ≤ 1/2
  switches : ∀ i, ∑ j, noise i j ≤ 0.001
  top : ∀ i j, P.p i j ≤ highTip x * pre i j + noise i j
  cold : ∀ i j, old i j = false → change i j = false →
    P.p i j ≤ lowTip x * pre i j + noise i j
  paid : ∀ i j, change i j = true → 0 < P.p i j → stock i = true
  inlet : ∀ i j, change i j = true → 0 < P.p i j →
    stock (P.next i j) = true → 0 < P.mark i j

namespace RaceRows
variable {P : Marked I A} {stock : I → Bool} {x : Plant}

theorem ceiling (r : RaceRows P stock x) (i : I) :
    ∑ j, P.p i j ≤ x.upper := by
  have hp : ∑ j, r.pre i j ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((add_le_add (r.draws i true) (r.draws i false)).trans
      (by norm_num))
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases r.old i j <;> simp
  refine (sum_le_sum fun j _ => r.top i j).trans ?_
  rw [sum_add_distrib,←mul_sum]
  cases x <;> norm_num [Plant.upper,highTip] <;> linarith [r.switches i]

theorem missed (r : RaceRows P stock x) (i : I) (f : A → ℝ)
    (hf : ∀ j, f j ≤ P.p i j)
    (ha : ∀ j, 0 < f j → r.change i j = false) :
    ∑ j, f j ≤ 0.501 := by
  have hh : 0 ≤ highTip x := by cases x <;> norm_num [highTip]
  have hl : 0 ≤ lowTip x := by cases x <;> norm_num [lowTip]
  have he : ∀ j, f j ≤ highTip x * (if r.old i j = true then r.pre i j else 0) +
      lowTip x * (if r.old i j = false then r.pre i j else 0) + r.noise i j := by
    intro j
    cases ho : r.old i j
    · simp
      rcases le_or_gt (f j) 0 with hz|hz
      · exact hz.trans (add_nonneg (mul_nonneg hl (r.nn i j)) (r.extra i j))
      exact (hf j).trans (r.cold i j ho (ha j hz))
    simp
    exact (hf j).trans (r.top i j)
  refine (sum_le_sum fun j _ => he j).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (r.draws i true) hh)
    (mul_le_mul_of_nonneg_left (r.draws i false) hl)) (r.switches i)).trans ?_
  cases x <;> norm_num [highTip,lowTip]

theorem test (r : RaceRows P stock x) : Test P stock x.upper := by
  refine ⟨(discount_check x).1,r.ceiling,?_,?_⟩
  · intro i hi
    apply r.missed i _ (fun j => le_rfl)
    intro j hj
    cases hc : r.change i j
    · rfl
    exact (Bool.false_ne_true (hi.symm.trans (r.paid i j hc hj))).elim
  intro i _
  refine (r.missed i _ ?_ ?_).trans (by norm_num)
  · intro j
    split
    · exact le_rfl
    exact P.nn i j
  intro j hj
  cases hc : r.change i j
  · rfl
  split at hj
  · rename_i h
    exact ((r.inlet i j hc hj h.2).ne h.1.symm).elim
  exact (lt_irrefl _ hj).elim

variable [Fintype I]

theorem frequent (r : RaceRows P stock x) {R c C : ℝ} (hc : 0 < c)
    (h : 0.995^2*(match x with | .catalyst => 0.787 | .exchange => 0.907) ≤ R) :
    ∀ᶠ n in atTop, ∀ (w : I → ℝ) (s : ℝ), (∀ i, 0 ≤ w i) → 0 ≤ s →
      ∑ i, w i ≤ C*s →
      c*s*R^n ≤ ∑ i, w i * P.path n i 0 (fun _ => 1) →
      (∑ i, w i * P.path n i 0 (fun _ => 1))/2 ≤
        ∑ i, w i * P.frequent n i (n/16) :=
  r.test.many hc ((discount_check x).2.trans_le (by cases x <;> exact h))

end RaceRows
end RenewableSelfRevision.ReadoutAudit
