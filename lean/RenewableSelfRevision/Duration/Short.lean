import RenewableSelfRevision.Duration.Drift

/-! A maximal estimate controls every cut in the ordered packet list.
The deterministic estimate also applies when the corrected process vanishes. -/
noncomputable section
namespace RenewableSelfRevision.Duration
open Markov Markov.Law Reserve Filter Topology
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A]
  (Q : Law S A) (o : S) (L : S → A → List ℝ)
  {T B x δ r : ℝ} {h : ℝ → ℕ} {i : S} {w : List A}

theorem positive_diffusive (hm : 0 < mean Q o L) (ht : 0 < T) :
    Unreliable Q L (horizon T) := by
  apply positive Q o L hm
  refine Tendsto.congr' ?_ ((Upper.horizon_tendsto ht).pos_mul_atTop ht tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  simp only [id_eq]
  field_simp

theorem negative_diffusive (hm : mean Q o L < 0) (ht : 0 < T) :
    Reliable Q L (horizon T) := by
  refine negative Q o L (T:=T+1) hm
    (tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const ht)) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB
  have hh : (horizon T B : ℝ) ≤ B^2*T := Nat.floor_le (by positivity)
  nlinarith

theorem correction_stock :
    ∃ D : ℝ, 0 < D ∧ ∀ {B x δ r : ℝ} {i : S} {w : List A}, 0 ≤ B →
      x ∈ Set.Icc (0:ℝ) (1-δ) → 2*r+D ≤ δ*B →
      (∀ k, |Q.partialSum (Q.correct o (net L)) i w k| ≤ r) → fundedFrom Q L B x i w := by
  obtain ⟨K,hK,hL⟩ := Perron.finite_lists (fun _ : Unit => L)
  obtain ⟨U,hU,hf⟩ := finite_bound (Q.corrector o (Q.row (net L)))
  refine ⟨4*U+2*K,by positivity,?_⟩
  intro B x δ r i w hB hx hr hg
  have hp (k : ℕ) : |Q.partialSum (net L) i w k| ≤ r+2*U := by
    have hh := abs_le.mp (hg k)
    unfold partialSum at hh ⊢
    rw [telescope] at hh
    have hn := abs_le.mp (hf i)
    have hl := abs_le.mp (hf (Q.last i (w.take k)))
    rw [abs_le]
    constructor <;> linarith
  apply interval_funded Q L hB hx
  intro a b c e
  have hv := Q.segment_correction L hK.le (hL ()) i w a.length (a++b).length
  rw [e,List.take_left,List.append_assoc,List.take_left,List.sum_append,add_sub_cancel_left] at hv
  linarith only [hv,hr,(abs_le.mp (hp (Q.completed L i w a.length))).1,
    (abs_le.mp (hp (Q.completed L i w (a++b).length))).2]

theorem short_bound (hm : mean Q o L = 0) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B in atTop, ∀ x ∈ Set.Icc (0:ℝ) (1-δ), ∀ n : ℕ, ∀ i,
      1-prob Q L B x n i ≤ ((n:ℝ)/B^2)*C := by
  obtain ⟨D,hD,hf⟩ := correction_stock Q o L
  obtain ⟨M,hM,hk⟩ := finite_bound (fun ia : S × A => Q.correct o (net L) ia.1 ia.2)
  have hc : ∀ i a, ‖Q.correct o (net L) i a‖ ≤ M := by
    intro i a
    rw [Real.norm_eq_abs]
    exact hk (i,a)
  refine ⟨16*M^2/δ^2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*D/δ)] with B hB hd x hx n i
  have hp : 0 < δ*B/4 := by positivity
  have hr : 2*(δ*B/4)+D ≤ δ*B := by linarith [(div_le_iff₀ hδ).mp hd]
  have hl := Order.exit_bound Q hp.le (Q.correct_centered o hm) hc n i 0
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hl
  rw [prob,← complement]
  refine le_trans (b:=Q.probability n i (Order.exitEvent Q (Q.correct o (net L)) i 0 (δ*B/4)))
    (Q.probability_mono fun w _ hw => ?_) ?_
  · by_contra hn
    refine hw (hf hB.le hx hr fun k => ?_)
    have he := lt_of_not_ge (fun e => hn ⟨k,e⟩)
    simpa [Real.norm_eq_abs] using he.le
  · rw [← le_div_iff₀ (sq_pos_of_pos hp)] at hl
    exact hl.trans_eq (by field_simp; ring)

theorem short (hm : mean Q o L = 0)
    (hh : Tendsto (fun B => (h B:ℝ)/B^2) atTop (𝓝 0)) : Reliable Q L h := by
  intro δ hδ θ hθ
  obtain ⟨C,_,hb⟩ := short_bound Q o L hm hδ
  have he := hh.mul_const C
  rw [zero_mul] at he
  filter_upwards [hb,he.eventually_lt_const (sub_pos.mpr hθ)] with B hB heB x hx i
  linarith [hB x hx (h B) i]

end RenewableSelfRevision.Duration
