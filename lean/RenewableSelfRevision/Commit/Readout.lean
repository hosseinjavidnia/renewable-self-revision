import RenewableSelfRevision.Commit.Coupon
import RenewableSelfRevision.Learning.Precision
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Predictor Real Finset

structure Device where
  S : Type
  outcomes : Fintype S
  p : S → ℝ
  v : S → ℝ
  ok : @Law S outcomes p
  signed : ∀ i, |v i| ≤ 1

attribute [instance] Device.outcomes

namespace Device
variable (D : Device)
def value := expectation D.p D.v
def probability {n : ℕ} (x : Fin n → D.S) := ∏ i, D.p (x i)
def average {n : ℕ} (x : Fin n → D.S) := (∑ i, D.v (x i))/n

theorem bounded : |D.value| ≤ 1 := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g:=D.p) ?_) D.ok.sum.le
  intro i _
  rw [abs_mul,abs_of_nonneg (D.ok.nn _)]
  exact mul_le_of_le_one_right (D.ok.nn _) (D.signed i)

theorem normalized (n : ℕ) : Law (D.probability (n:=n)) := by
  refine ⟨fun x => prod_nonneg (fun _ _ => D.ok.nn _),?_⟩
  rw [show (∑ x : Fin n → D.S,D.probability x) = ∏ _i : Fin n, ∑ j, D.p j from
    (Fintype.prod_sum (fun _i : Fin n => D.p)).symm]
  simp [D.ok.sum]

def tilted (z : ℝ) (s : D.S) := D.p s * exp (z*(D.v s-D.value)-z^2/2)
theorem price (z : ℝ) : ∑ s, D.tilted z s ≤ 1 := by
  have hh := sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hoeffding_chord D.bounded (D.signed i) z) (D.ok.nn i)
  apply hh.trans_eq
  simp only [mul_add,mul_one,sum_add_distrib,D.ok.sum,add_eq_left]
  simp_rw [mul_left_comm (D.p _) (chordSlope _ _),mul_sub]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,←sum_mul,D.ok.sum,one_mul]
  simp [value,expectation]

def weight {n : ℕ} (z : ℝ) (x : Fin n → D.S) :=
  exp (z*n*(D.average x-D.value)-n*(z^2/2))

theorem paid {n : ℕ} (hn : 0 < n) (z : ℝ) :
    expectation (D.probability (n:=n)) (D.weight z) ≤ 1 := by
  have hh (x : Fin n → D.S) : D.probability x * D.weight z x = ∏ i,D.tilted z (x i) := by
    simp only [tilted,prod_mul_distrib,←Real.exp_sum,probability,weight]
    rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,average]
    congr 2
    have h : (0:ℝ) < n := by positivity
    field_simp
  unfold expectation
  simp_rw [hh]
  rw [←Fintype.prod_sum (fun _ : Fin n => D.tilted z),prod_const]
  exact pow_le_one₀ (sum_nonneg fun _ _ => mul_nonneg (D.ok.nn _) (exp_pos _).le) (D.price z)

theorem concentration {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    1-2*exp (-(n*r^2/2)) ≤
      ∑ x : Fin n → D.S, if |D.average x-D.value| ≤ r then D.probability x else 0 := by
  let c := exp (n*r^2/2)
  have hc : 0 < c := exp_pos _
  have bound (x : Fin n → D.S) :
      D.probability x*c ≤ (if |D.average x-D.value| ≤ r then D.probability x else 0)*c +
        D.probability x*D.weight r x + D.probability x*D.weight (-r) x := by
    have hx := (D.normalized n).nn x
    have hh : 0 < D.weight r x := exp_pos _
    have hl : 0 < D.weight (-r) x := exp_pos _
    split
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg hx hh.le))
        (mul_nonneg hx hl.le)
    rename_i h
    rw [zero_mul,zero_add]
    have hp : 0 ≤ r*n := by positivity
    rcases le_abs.mp (le_of_not_ge h) with ha|ha
    · apply le_add_of_le_of_nonneg _ (mul_nonneg hx hl.le)
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left ha hp])) hx
    apply le_add_of_nonneg_of_le (mul_nonneg hx hh.le)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left ha hp])) hx
  have ht := sum_le_sum (s:=Finset.univ) fun x _ => bound x
  rw [←sum_mul,(D.normalized n).sum,one_mul,sum_add_distrib,sum_add_distrib,←sum_mul] at ht
  apply le_of_mul_le_mul_right _ hc
  rw [sub_mul,one_mul,mul_assoc,exp_neg,show _ = c from rfl,inv_mul_cancel₀ hc.ne']
  have hm := D.paid hn r
  have hl := D.paid hn (-r)
  unfold expectation at hm hl
  linarith

end Device
end RenewableSelfRevision.Commit
