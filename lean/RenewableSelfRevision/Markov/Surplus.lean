import RenewableSelfRevision.Markov.Excursions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Filter Real Topology
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) {Y : S → A → ℝ}

/-- Second-moment control of omitted probability under arbitrary dependence. -/
theorem weighted_event (n : ℕ) (i : S) (f : List A → ℝ) (P : List A → Prop) :
    (Q.expect n i (fun v => if P v then f v else 0))^2 ≤
      Q.expect n i (fun v => f v ^ 2) * Q.probability n i P := by
  unfold probability expect
  simp only [smul_eq_mul]
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun v _ =>
    mul_nonneg (Q.weightPath_nn i v) (sq_nonneg _))
    (fun v _ => mul_nonneg (Q.weightPath_nn i v) (by split_ifs <;> norm_num)) ?_
  intro v _
  split_ifs <;> ring

theorem negligible_excursions {s d C κ : ℝ} (hs : 0 < s) (hd : 0 < d) (hκ : 0 < κ)
    (hC : 0 < C) {n : ℝ → ℕ} (hn : Tendsto n atTop atTop)
    {T : ℝ} (ht : ∀ᶠ B in atTop, (n B:ℝ)+1 ≤ T*B^2) :
    Tendsto (fun B => C * exp (-d*(n B:ℝ)) +
      ((n B:ℝ)+1)^2 * (C * exp (-s*(κ*B)))) atTop (𝓝 0) := by
  have ha : Tendsto (fun B => C * exp (-d*(n B:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
       ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop hd)).const_mul C
  have hb : Tendsto (fun B : ℝ => B^4 * exp (-s*(κ*B))) atTop (𝓝 0) := by
    simpa only [rpow_ofNat,neg_mul,mul_assoc] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (s*κ) (mul_pos hs hκ)
  have hc : Tendsto (fun B => ((n B:ℝ)+1)^2 * (C * exp (-s*(κ*B)))) atTop (𝓝 0) := by
    have hu := hb.const_mul (T^2*C)
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [ht] with B he
    have h := pow_le_pow_left₀ (by positivity) he 2
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C * exp (-s*(κ*B)))).trans_eq
      (by ring)
  simpa only [add_zero] using ha.add hc

variable [Fintype S] (o : S)
theorem surplus_small (hY : Q.center o (Q.row Y) < 0)
    {κ : ℝ} (hκ : 0 < κ) {n : ℝ → ℕ} (hn : Tendsto n atTop atTop)
    {T : ℝ} (ht : ∀ᶠ B in atTop, (n B:ℝ)+1 ≤ T*B^2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ B in atTop, ∀ i, Q.probability (n B) i (fun v => ¬Q.good Y i (κ*B) v) ≤ ε := by
  obtain ⟨s,d,C,hs,hd,hC,h⟩ := Q.negative_moment o hY
  have hu := negligible_excursions hs hd hκ hC hn ht
  filter_upwards [hu.eventually (gt_mem_nhds he)] with B hb
  exact fun i => (Q.failed_good_bound hs hd hC _ h _ i).trans (le_of_lt hb)

theorem weighted_surplus_small (hY : Q.center o (Q.row Y) < 0)
    {κ : ℝ} (hκ : 0 < κ) {n : ℝ → ℕ} (hn : Tendsto n atTop atTop)
    {T : ℝ} (ht : ∀ᶠ B in atTop, (n B:ℝ)+1 ≤ T*B^2)
    {U ε : ℝ} (hu : 0 < U) (he : 0 < ε) :
    ∀ᶠ B in atTop, ∀ i, ∀ f : List A → ℝ, Q.expect (n B) i (fun v => f v^2) ≤ U →
      |Q.expect (n B) i (fun v => if ¬Q.good Y i (κ*B) v then f v else 0)| ≤ ε := by
  filter_upwards [Q.surplus_small o hY hκ hn ht (show 0 < ε^2/U by positivity)] with B hb
  intro i f hf
  let P := fun v => ¬Q.good Y i (κ*B) v
  have hP : 0 ≤ Q.probability (n B) i P :=
    sum_nonneg fun v _ => mul_nonneg (Q.weightPath_nn i v) (by dsimp only; split_ifs <;> norm_num)
  have h := (Q.weighted_event (n B) i f P).trans (mul_le_mul hf (hb i) hP hu.le)
  rw [mul_div_cancel₀ _ hu.ne'] at h
  have heq : (fun v => if ¬Q.good Y i (κ*B) v then f v else 0) =
      (fun v => @ite ℝ (P v) (Classical.propDecidable (P v)) (f v) 0) := by
    funext v; by_cases h : Q.good Y i (κ*B) v <;> simp [P,h]
  rw [heq]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h he.le)

end RenewableSelfRevision.Markov.Law
