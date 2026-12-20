import RenewableSelfRevision.HistoricalFamilyAudit.Vector
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open HistoricalDynamics
namespace Balance
variable {I J Z : Type*} (p : Balance I J) (s : Supply I J)

/-- An alternating challenge must be met once each epoch. Intermediate
nonmatching steps can be inserted but cannot earn a positive credit. -/
structure Trace (cap debit net : ℝ) (H : ℕ) (matching : ℕ → ℕ → Prop) where
  x : ℕ → ℕ → ℝ
  start : x 0 0 ≤ cap
  legal : ∀ n, 0 ≤ x n 0
  fees : ℕ → ℕ → ℝ
  nonneg : ∀ n k, 0 ≤ fees n k
  mandatory : ∀ n, debit ≤ fees n H
  earns : ∀ n k, k < H →
    (matching n k → x n (k+1) + fees n (k+1) ≤ x n k + fees n k + net) ∧
    (¬matching n k → x n (k+1) + fees n (k+1) ≤ x n k + fees n k)
  fresh : ∀ n, fees n 0 = 0
  chain : ∀ n, x (n+1) 0 ≤ x n H

namespace Trace
variable {cap debit net : ℝ} {H : ℕ} {m : ℕ → ℕ → Prop}
    (t : Trace cap debit net H m)

theorem upper (n i : ℕ) (hi : i ≤ H) :
    t.x n i + t.fees n i ≤ t.x n 0 + i * max net 0 := by
  induction i with
  | zero => simp [t.fresh]
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    refine le_trans ?_ (add_le_add_right (ih (Nat.le_of_succ_le hi)) _)
    by_cases h : m n i
    · exact (t.earns n i hi).1 h |>.trans (by gcongr; exact le_max_left _ _)
    · exact (t.earns n i hi).2 h |>.trans (le_add_of_nonneg_right (le_max_right _ _))

include t in
theorem rate : debit ≤ H * max net 0 := by
  have hd := driftNeeded (x := fun n => t.x n 0) (a := H * max net 0 - debit)
    (fun n => by linarith [t.upper n H le_rfl,t.mandatory n,t.chain n]) t.legal
  linarith

include t in
theorem net_needed (hd : 0 < debit) : debit ≤ H * net := by
  have hr := t.rate
  rcases le_total net 0 with h|h
  · rw [max_eq_right h,mul_zero] at hr
    exact (not_lt.mpr hr hd).elim
  · simpa [max_eq_left h] using hr

/-- Immediately before the first compatible gain, the demanded charge is
already removed and no prefix had a positive gain. -/
theorem first (k : ℕ) (hk : k ≤ H) (h : ∀ j, j < k → ¬m 0 j) :
    t.x 0 k + t.fees 0 k ≤ cap := by
  induction k with
  | zero => simpa [t.fresh] using t.start
  | succ k ih =>
    exact ((t.earns 0 k hk).2 (h k (Nat.lt_succ_self k))).trans
      (ih (Nat.le_of_succ_le hk) (fun j hj => h j (Nat.lt_succ_of_lt hj)))

end Trace

theorem delayed {m : ℕ → ℕ → Prop}
    (hw : Trace p.E p.ρ (s.g-p.μ) p.H m)
    (hq : ∀ i, Trace (p.Q i) (p.d i) (s.a i) p.H m)
    (hu : ∀ j, Trace (p.U j) (p.r j) (s.b j) p.H m)
    (ha : ∀ i, 0 ≤ s.a i) (hb : ∀ j, 0 ≤ s.b j)
    (k : ℕ) (hk : k < p.H) (hm : ∀ i, i < k → ¬m 0 i)
    (paid : p.ρ ≤ hw.fees 0 k ∧ p.μ < hw.x 0 k)
    (repair : ∀ i,p.d i ≤ (hq i).fees 0 k ∧ 0 < (hq i).x 0 k)
    (revise : ∀ j,p.r j ≤ (hu j).fees 0 k ∧ 0 ≤ (hu j).x 0 k) :
    p.startup ∧ p.renewable s := by
  refine ⟨⟨?_,fun i => ?_,fun j => ?_⟩,hw.net_needed p.toll,fun i => ?_,fun j => ?_⟩
  · linarith [hw.first k hk.le hm,paid.1,paid.2]
  · linarith [(hq i).first k hk.le hm,(repair i).1,(repair i).2]
  · linarith [(hu j).first k hk.le hm,(revise j).1,(revise j).2]
  · simpa [max_eq_left (ha i)] using (hq i).rate
  · simpa [max_eq_left (hb j)] using (hu j).rate

theorem finite_switch {x : ℕ → ℝ} {j : J} (hj : 0 < p.r j)
    (h0 : x 0 ≤ p.U j) (h : ∀ n,x (n+1) ≤ x n - p.r j)
    (n : ℕ) (hx : 0 ≤ x n) : n ≤ ⌊p.U j / p.r j⌋₊ :=
  Nat.le_floor ((preload hj h hx).trans (div_le_div_of_nonneg_right h0 hj.le))

theorem flux {R : Type*} [Preorder R] (f : R → Supply I J)
    (hg : Monotone (fun u => (f u).g)) (ha : ∀ i, Monotone (fun u => (f u).a i))
    (hb : ∀ j, Monotone (fun u => (f u).b j)) :
    IsUpperSet {u | p.startup ∧ p.renewable (f u)} := by
  intro u v huv hu
  obtain ⟨h,hw,hq,hr⟩ := hu
  exact ⟨h,hw.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hg huv) _)
    (Nat.cast_nonneg _)),fun i => (hq i).trans (mul_le_mul_of_nonneg_left (ha i huv)
    (Nat.cast_nonneg _)), fun j => (hr j).trans (mul_le_mul_of_nonneg_left (hb j huv)
    (Nat.cast_nonneg _))⟩

end Balance
end RenewableSelfRevision.HistoricalFamilyAudit
