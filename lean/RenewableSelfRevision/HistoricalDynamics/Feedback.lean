import RenewableSelfRevision.HistoricalDynamics.FieldBounds

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Feedback
open Filter Topology MeasureTheory Real

/-- Two-state drift comparison for a common minorization on a sublevel. -/
theorem contraction {q B R ε δ : ℝ} (hq : 0 ≤ q) (hu : q < 1)
    (hB : 0 ≤ B) (hR : 0 < R) (hr : 2*B < (1-q)*R)
    (hd : 0 < δ) (hw : δ*B < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ s ≥ (0:ℝ),
    2*(1 - if s ≤ R then ε else 0)+δ*(q*s+2*B) ≤ r*(2+δ*s) := by
  let a := (2+δ*(q*R+2*B))/(2+δ*R)
  let b := 1-ε+δ*B
  have ha : a < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2+δ*R)).2
    nlinarith [mul_lt_mul_of_pos_left hr hd]
  have hq' : q ≤ a := by
    apply (le_div_iff₀ (by positivity : 0 < 2+δ*R)).2
    nlinarith
  have hb : b < 1 := by unfold b; linarith
  refine ⟨max a b,hq.trans (hq'.trans (le_max_left _ _)),max_lt ha hb,?_⟩
  intro s hs
  have h1 : q ≤ max a b := hq'.trans (le_max_left a b)
  by_cases hh : s ≤ R
  · rw [if_pos hh]
    have h2 : 1-ε+δ*B ≤ max a b := le_max_right a b
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hd.le hs)]
  · rw [if_neg hh]
    have h3 := (div_le_iff₀ (by positivity : 0 < 2+δ*R)).mp (le_max_left a b)
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hd.le (sub_nonneg.mpr (le_of_not_ge hh)))]

theorem momentDecay {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) (V : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, V (i+1) ≤ q * V i + (1-q)*C) :
    (∀ n, V n ≤ q^n * V 0 + C) ∧ ∀ b : ℝ, (∀ᶠ n in atTop, b ≤ V n) → b ≤ C := by
  have hi (n : ℕ) : V n ≤ q^n * V 0 + C := by
    induction n with
    | zero => simp [hC]
    | succ n ih =>
      rw [pow_succ']
      nlinarith [h n,mul_le_mul_of_nonneg_left ih hq]
  refine ⟨hi,fun b hb => ?_⟩
  have ht : Tendsto (fun n : ℕ => q^n * V 0 + C) atTop (𝓝 C) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).mul_const (V 0)).add_const C
  exact ge_of_tendsto ht (hb.mono (fun n hn => hn.trans (hi n)))

theorem weightedTail {D : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (hd : ∀ n, 0 ≤ D n) (h : ∀ n, D (n+1) ≤ r*D n) :
    (∀ n, D n ≤ D 0 * r^n) ∧ Summable D ∧ Tendsto D atTop (𝓝 0) := by
  have hh (n : ℕ) : D n ≤ D 0 * r^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; nlinarith [h n,mul_le_mul_of_nonneg_left ih hr]
  have hs := Summable.of_nonneg_of_le hd hh ((summable_geometric_of_lt_one hr hu).mul_left (D 0))
  exact ⟨hh,hs,hs.tendsto_atTop_zero⟩

end RenewableSelfRevision.HistoricalDynamics.Feedback
