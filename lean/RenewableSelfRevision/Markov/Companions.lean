import RenewableSelfRevision.Markov.Inner

/-! All surplus stores can be tested on the same history. Dependence with
critical stores, marks and each other is unrestricted. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve RenewableSelfRevision.Coefficient Filter Topology Finset
open scoped Classical
variable {S A κ : Type*} [Fintype S] [Fintype A] [Fintype κ]
    (Q : Law S A) (o : S) (L : κ → S → A → List ℝ)
    {B C T : ℝ} {x : κ → ℝ} {i : S} {w : List A}

def holds (B : ℝ) (x : κ → ℝ) := ∀ j, 0 ≤ x j ∧ x j ≤ B/3

def checks (C : ℝ) (i : S) (w : List A) :=
  ∀ j, Q.good (net (L j)) i ((1/4)*C) w

theorem checks_restore :
    ∀ᶠ C in atTop, ∀ B, C ≤ B → ∀ i w, Q.checks L C i w → ∀ x, holds B x →
      (∀ j, funded B (B-x j) (Q.book (L j) i w)) ∧ holds B (Q.balances L x i w) := by
  obtain ⟨K,hK,h⟩ := finite_bound (fun p : κ × S × A =>
    ((L p.1 p.2.1 p.2.2).map (fun x => |x|)).sum)
  have hl (j : κ) : boundedLists (L j) K := fun i a n =>
    (absolute_list_bound _ _).trans ((le_abs_self _).trans (h (j,i,a)))
  filter_upwards [eventually_ge_atTop (24*K)] with C hC
  intro B hB i w hw x hx
  have he (j : κ) := Q.reserve_reset (L j) hK.le (hl j) (hx j).1 (hx j).2
    (by linarith : 1/4*C+2*K ≤ B/3) (hw j)
  exact ⟨fun j => (he j).1,fun j => ⟨end_nonneg (hx j).1 _, (he j).2⟩⟩

omit [Fintype S] in
theorem loss_sum (C : ℝ) (n : ℕ) (i : S) (f : List A → ℝ) (hf : ∀ w, 0 ≤ f w) :
    Q.expect n i f - Q.expect n i (fun w => if Q.checks L C i w then f w else 0) ≤
      ∑ j, Q.expect n i (fun w => if ¬Q.good (net (L j)) i (1/4*C) w then f w else 0) := by
  unfold expect
  rw [← sum_sub_distrib,sum_comm (s := (univ : Finset κ))]
  refine sum_le_sum fun w _ => ?_
  simp only [smul_eq_mul,← mul_sum,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Q.weightPath_nn i w)
  by_cases hc : Q.checks L C i w
  · rw [if_pos hc,sub_self]
    exact sum_nonneg fun _ _ => by split_ifs <;> simp [hf]
  · rw [if_neg hc,sub_zero]
    obtain ⟨j,hj⟩ := not_forall.mp hc
    exact le_trans (le_of_eq (if_pos hj).symm)
      (single_le_sum (f := fun b => if ¬Q.good (net (L b)) i (1/4*C) w then f w else 0)
        (fun _ _ => by dsimp only; split_ifs <;> simp [hf]) (mem_univ j))

theorem horizon_growth (ht : 0 < T) :
    Tendsto (horizon T) atTop atTop ∧
    ∀ᶠ C in atTop, (horizon T C:ℝ)+1 ≤ (T+1)*C^2 := by
  constructor
  · exact tendsto_nat_floor_atTop.comp
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).atTop_mul_const ht)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with C hC
    unfold horizon
    nlinarith only [hC,Nat.floor_le (mul_nonneg (sq_nonneg C) ht.le)]

theorem covered_loss (ht : 0 < T) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    {U ε : ℝ} (hu : 0 < U) (he : 0 < ε) :
    ∀ᶠ C in atTop, ∀ i, ∀ f : List A → ℝ, (∀ w, 0 ≤ f w) →
      Q.expect (horizon T C) i (fun v => f v^2) ≤ U →
      Q.expect (horizon T C) i f - ε ≤ Q.expect (horizon T C) i
        (fun w => if Q.checks L C i w then f w else 0) := by
  let δ := ε / (Fintype.card κ + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have h := fun j => Q.weighted_surplus_small o (hL j) (by norm_num : (0:ℝ) < 1/4)
    (horizon_growth ht).1 (horizon_growth ht).2 hu hd
  filter_upwards [eventually_all.mpr h] with C hC
  intro i f hf hu'
  rw [sub_le_comm]
  apply (Q.loss_sum L C _ i f hf).trans
  refine (sum_le_sum (fun j _ => (abs_le.mp (hC j i f hu')).2)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have heq : ((Fintype.card κ : ℝ)+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [heq,hd]

end RenewableSelfRevision.Markov.Law
