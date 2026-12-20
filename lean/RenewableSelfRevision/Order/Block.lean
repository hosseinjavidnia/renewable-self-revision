import RenewableSelfRevision.Order.Return
import RenewableSelfRevision.Markov.Companions

/-!
# Single-block confinement with all companions on the same history

The return probability is fixed before choosing the ratio of capacity to the
square root of the block length. Subtraction bounds the cost of the maximum
and the surplus-store failures, with no conditional independence assumption.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law MeasureTheory Filter Set Topology Reserve
open scoped Classical

variable {S A E κ : Type*} [Fintype S] [Fintype A] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) (o : S) (L : κ → S → A → List ℝ)
    {M : S → A → E} {K c p C B : ℝ}

omit [Fintype S] in
theorem indicator_sq (n : ℕ) (i : S) (P : List A → Prop) :
    Q.expect n i (fun w => (if P w then (1:ℝ) else 0)^2) ≤ 1 := by
  refine le_trans (Q.expect_mono (fun w _ => ?_)) (Q.expect_const n i (1:ℝ)).le
  split_ifs <;> simp

theorem companion_loss (hl : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ C : ℝ in atTop, ∀ i P, Q.probability (horizon 1 C) i P - ε ≤
      Q.probability (horizon 1 C) i (fun w => P w ∧ Q.checks L C i w) := by
  filter_upwards [Q.covered_loss o L one_pos hl one_pos he] with C hh
  intro i P
  have h := hh i (fun w => if P w then (1:ℝ) else 0) (by intro w; dsimp only; split_ifs <;> norm_num)
    (indicator_sq Q _ _ _)
  refine h.trans_eq (Q.expect_congr fun w _ _ => ?_)
  by_cases h : Q.checks L C i w <;> simp [h]

omit [Fintype S] in
theorem exit_small (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (hc : 0 < c) (hK : K^2 ≤ p * c^2) (hC : 0 < C) (i : S) :
    Q.probability (horizon 1 C) i (exitEvent Q M i 0 (c*C)) ≤ p := by
  have hh := exit_bound Q (mul_pos hc hC).le hm hk (horizon 1 C) i 0
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
  have hn : (horizon 1 C:ℝ) ≤ C^2 := by simpa [horizon] using Nat.floor_le (sq_nonneg C)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos hc hC))
  exact hh.trans ((mul_le_mul hn hK (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring))

def block (L : κ → S → A → List ℝ) (M : S → A → E) (C c : ℝ)
    (i : S) (x : E) (w : List A) :=
  ‖x + Q.accumulated M i w‖ ≤ C ∧
  (∀ k, ‖Q.partialSum M i w k‖ ≤ c*C) ∧ Q.checks L C i w

omit [Fintype S] [Fintype κ] [InnerProductSpace ℝ E] in
theorem event_subtract (n : ℕ) (i : S) (P R U : List A → Prop)
    (h : ∀ w, P w → ¬R w → U w) :
    Q.probability n i P - Q.probability n i R ≤ Q.probability n i U := by
  rw [sub_le_iff_le_add]
  exact (Q.probability_mono (R := fun w => U w ∨ R w) (fun w _ hw =>
    or_iff_not_imp_right.mpr (h w hw))).trans (Q.probability_union _ _ _ _)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem uniform_block (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (hl : ∀ j, Q.center o (Q.row (net (L j))) < 0) :
    ∃ c p : ℝ, 0 < c ∧ 0 < p ∧ p < 1 ∧ ∀ᶠ C : ℝ in atTop, ∀ i,
      ∀ x ∈ carrier Q o M, ‖x‖ ≤ C →
      p ≤ Q.probability (horizon 1 C) i (block Q L M C c i x) := by
  obtain ⟨p,hp,hp₁,hret⟩ := final_return Q o hm hk
  let c := Real.sqrt (K^2/(p/4)) + 1
  have hc : 0 < c := by unfold c; positivity
  have hh : K^2 ≤ p/4*c^2 := by
    rw [← div_le_iff₀' (by positivity : 0 < p/4)]
    have h := Real.sq_sqrt (div_nonneg (sq_nonneg K) (by positivity : 0 ≤ p/4))
    unfold c
    nlinarith [Real.sqrt_nonneg (K^2/(p/4))]
  refine ⟨c,p/2,hc,half_pos hp,by linarith,?_⟩
  filter_upwards [hret,companion_loss Q o L hl (show 0 < p/4 by positivity),
    eventually_gt_atTop (0:ℝ)] with C hret' hcomp hC
  intro i x hx hx'
  have he : ‖C⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le),inv_mul_le_iff₀ hC,mul_one]
    exact hx'
  have hr := hret' i _ ((carrier Q o M).smul_mem _ hx) he
  have hc' := hcomp i (fun w => ‖C⁻¹ • x + finalScale Q M i C w‖ ≤ 1)
  have he' := exit_small Q hm hk hc hh hC i
  refine le_trans (by linarith only [hr,hc',he'] :
    p/2 ≤ Q.probability (horizon 1 C) i (fun w =>
      ‖C⁻¹ • x + finalScale Q M i C w‖ ≤ 1 ∧ Q.checks L C i w) -
        Q.probability (horizon 1 C) i (exitEvent Q M i 0 (c*C)))
    (event_subtract Q _ _ _ _ _ ?_)
  intro w hw hno
  obtain ⟨hw,hl'⟩ := hw
  rw [finalScale,← smul_add,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le),
    inv_mul_le_iff₀ hC,mul_one] at hw
  refine ⟨hw,fun k => ?_,hl'⟩
  exact le_of_not_gt fun h => hno ⟨k,by simpa using h.le⟩

end RenewableSelfRevision.Order
