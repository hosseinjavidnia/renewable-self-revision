import RenewableSelfRevision.Duration.Basic

/-! Positive mean use forces exhaustion on every superlinear horizon.
Negative mean gives uniform protection for every diffusive horizon. -/
noncomputable section
namespace RenewableSelfRevision.Duration
open Markov Markov.Law Reserve Filter Topology Real
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A]
  (Q : Law S A) (o : S) (L : S → A → List ℝ)
  {T : ℝ} {h : ℝ → ℕ}

omit [Fintype S] in
theorem neg_sum (i : S) (w : List A) :
    Q.accumulated (fun j a => -net L j a) i w = -Q.accumulated (net L) i w := by
  induction w generalizing i with
  | nil => simp [accumulated]
  | cons a w ih => rw [accumulated,ih,accumulated,neg_add]

theorem positive_exp (hm : 0 < mean Q o L) :
    ∃ s d C : ℝ, 0 < s ∧ 0 < d ∧ 0 < C ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, ∀ i,
        prob Q L B x n i ≤ C * exp (-d*n+s*(B+1)) := by
  have he : Q.center o (Q.row (fun i a => -net L i a)) = -mean Q o L := by
    simp [mean,center,row,Finset.sum_neg_distrib]
  obtain ⟨s,d,C,hs,hd,hC,h⟩ := Q.negative_moment o (he.trans_lt (neg_neg_of_pos hm))
  refine ⟨s,d,C,hs,hd,hC,?_⟩
  intro B hB x hx n i
  rw [exp_add,← mul_assoc,show s*(B+1) = -s*(-(B+1)) by ring]
  refine le_trans ?_ (Q.tail n i hs _ (h n i))
  refine Q.probability_mono fun v _ hv => ?_
  rw [neg_sum]
  linarith [total_le Q L hB hx hv]

theorem positive (hm : 0 < mean Q o L)
    (hh : Tendsto (fun B => (h B:ℝ)/B) atTop atTop) : Unreliable Q L h := by
  obtain ⟨s,d,C,hs,hd,hC,hp⟩ := positive_exp Q o L hm
  intro θ hθ
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  rw [mul_zero] at he
  filter_upwards [hh.eventually (eventually_ge_atTop ((2*s+1)/d)),
    eventually_ge_atTop (1:ℝ),he.eventually_lt_const hθ] with B hB hb hn x hx i
  have hb' := zero_lt_one.trans_le hb
  have hq := (div_le_div_iff₀ hd hb').mp hB
  refine (hp B hb'.le x hx.1 (h B) i).trans_lt (lt_of_le_of_lt ?_ hn)
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hb hs.le]

theorem negative (hm : mean Q o L < 0)
    (hh : Tendsto h atTop atTop)
    (hu : ∀ᶠ B in atTop, (h B:ℝ)+1 ≤ T*B^2) : Reliable Q L h := by
  obtain ⟨K,hK,hL⟩ := Perron.finite_lists (fun _ : Unit => L)
  intro δ hδ θ hθ
  have he := Q.surplus_small o hm (half_pos hδ) hh hu
    (show 0 < (1-θ)/2 by linarith)
  filter_upwards [he,eventually_ge_atTop (4*K/δ),eventually_ge_atTop (0:ℝ)] with
    B heB hB hb x hx i
  have hr : δ/2*B+2*K ≤ δ*B := by linarith [(div_le_iff₀ hδ).mp hB]
  have hl : Q.probability (h B) i (fun v => ¬ fundedFrom Q L B x i v) ≤ (1-θ)/2 := by
    refine le_trans ?_ (heB i)
    exact Q.probability_mono fun _ _ hf hg =>
      hf (good_funded Q L hb hx hK.le (hL ()) hr hg)
  rw [complement] at hl
  unfold prob
  linarith

end RenewableSelfRevision.Duration
