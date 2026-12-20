import RenewableSelfRevision.Service.Chi
import RenewableSelfRevision.Markov.Excursions

/-! A complete block upper bound with a single bounded residual cost.
All capacities above one threshold and every integer length are covered. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov Markov.Law MeasureTheory Coefficient Upper Joint Filter Topology
open scoped NNReal Classical
variable {S A κ E : Type*} [Fintype A] (Q : Law S A)

theorem normalized_pay (a : ℝ) (i : S) (P : List A → Prop) (n : ℕ) :
    Q.expect n i (pay (fun _ w => -(w.length:ℝ)*a) i P) =
      Q.probability n i P * Real.exp (-(n:ℝ)*a) := by
  rw [probability,← expect_mul]
  refine Q.expect_congr fun w hw _ => ?_
  by_cases h : P w <;> simp [pay,hw,h]

theorem unmarked_power {N : ℕ} (hN : 0 < N) (H : S → List A → Prop)
    {a : ℝ} (ha : a ≤ 0) (hb : ∀ i, Q.probability N i (H i) ≤ Real.exp (N*a))
    (n : ℕ) (i : S) (P : List A → Prop)
    (hi : containsBlocks Q N H i (admitted Q i P n)) :
    Q.probability n i P ≤ Real.exp (-(N:ℝ)*a) * Real.exp (n*a) := by
  let c (_ : S) (w : List A) := -(w.length:ℝ)*a
  have hc (j : S) (u v : List A) : c j (u++v) = c j u + c (Q.last j u) v := by
    simp [c,add_mul,add_comm]
  have hblock (j : S) : Q.expect N j (pay c j (H j)) ≤ 1 := by
    rw [normalized_pay]
    refine le_trans (mul_le_mul_of_nonneg_right (hb j) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
  have hr (j : S) : Q.expect (n%N) j (fun w => Real.exp (c j w)) ≤ Real.exp (-(N:ℝ)*a) := by
    rw [← Q.expect_const (n%N) j (Real.exp (-(N:ℝ)*a))]
    apply Q.expect_mono
    intro w hw
    unfold c
    rw [Real.exp_le_exp,hw]
    exact mul_le_mul_of_nonpos_right
      (neg_le_neg (by exact_mod_cast (Nat.mod_lt n hN).le)) ha
  have e : Q.probability n i P = Q.probability n i (admitted Q i P n) := by
    apply Q.expect_congr
    intro w hw ha'
    simp [admitted,ha',hw]
  have h := repeated Q c hc H hblock hr (n/N) i _ hi
  rw [Nat.div_add_mod,normalized_pay] at h
  rw [e]
  have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (n*a)).le
  rwa [mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one] at he

variable [Fintype S] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
    (P : ℝ → S → List A → Prop)

theorem uniform_upper (hy : Q.center o (Q.row Y) = 0)
    (hi : BlockInclusion Q o Y X (box κ) (fun B _ => P B))
    {r : ℝ} (hn : r ≤ 0) (hr : -chi X (Lower.lawMap Q o Y) < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
      Q.probability n i (P B i) ≤ C * Real.exp (n * (r/B^2)) := by
  let L := Lower.lawMap Q o Y
  have hg := box_geometry (κ:=κ)
  rw [chi_eq,neg_neg] at hr
  have hu := (full_limit X (box κ) L 0 hg.down hg.nn hg.compact.isClosed
    hg.pos hg.box).eventually_lt_const hr
  obtain ⟨T,ht,hT⟩ := (hu.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨δ,hδ,hi'⟩ := hi T hT
  have hm := (Real.log_lt_iff_lt_exp
    (full_pos X _ L 0 hg.down hg.nn hg.compact.isClosed hg.pos hg.box hT.le)).mp
      ((div_lt_iff₀ hT).mp ht)
  rw [full_eq _ _ _ _ hT.le hg.compact.isClosed,
    ← zero_margin_integral _ _ _ _ _ hg.compact.isClosed ⟨_,hg.box⟩] at hm
  have h := weighted_upper Q o _ hT.le _ _ (Q.correct_centered o hy)
    (relaxed_closed X T (box κ)) hδ hm
  refine ⟨Real.exp (-(r*T)),Real.one_le_exp_iff.mpr (neg_nonneg.mpr
    (mul_nonpos_of_nonpos_of_nonneg hn hT.le)),?_⟩
  filter_upwards [h,horizon_positive hT,hi',eventually_gt_atTop (0:ℝ)] with B hB hN hinc hb n i
  let H (j : S) (v : List A) := (δ B,Q.scaledPath (Q.correct o Y) j T B v) ∈ relaxed T (box κ) X
  have hs : r*T ≤ (horizon T B:ℝ)*(r/B^2) := by
    have le : (horizon T B:ℝ) ≤ B^2*T := Nat.floor_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonpos_right le
      (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)))
    exact le_of_eq (by field_simp)
  have he (j : S) : Q.probability (horizon T B) j (H j) ≤ Real.exp ((horizon T B:ℝ)*(r/B^2)) := by
    have hj := hB j
    rw [← block_price] at hj
    have eq : Q.probability (horizon T B) j (H j) =
        Q.expect (horizon T B) j (pay (Upper.score Q (Q.correct o Y) 0 B) j (H j)) := by
      apply Q.expect_congr
      intro w _ _
      simp [pay,Upper.score]
    rw [eq]
    exact hj.le.trans (Real.exp_le_exp.mpr hs)
  have hl : containsBlocks Q (horizon T B) H i (admitted Q i (P B i) n) :=
    fun u v w len hx => hinc 1 one_pos i u v w len hx.1 hx.2.1
  refine (unmarked_power Q hN H
    (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)) he n i _ hl).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_le_exp,neg_mul]
  exact neg_le_neg hs

end RenewableSelfRevision.Service
