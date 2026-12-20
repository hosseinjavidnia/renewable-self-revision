import RenewableSelfRevision.Markov.Invariance
import RenewableSelfRevision.Markov.Exponential
import RenewableSelfRevision.Coefficient.WeightedLimit
import RenewableSelfRevision.Wiener.Reflection

/-! Upper transfer for a moving closed event. Terminal exponential moments
come from the centered finite-state process, uniformly in the initial mode. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov Markov.Law MeasureTheory Filter Topology Finset
open scoped Classical

variable {S A E : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (M : S → A → E)
  {T : ℝ} (hT : 0 ≤ T) (g : E →L[ℝ] ℝ)
  (G : Set (ℝ × C(Time T,E)))

def weight (p : ℝ × C(Time T,E)) :=
  G.indicator (fun z => Wiener.terminalWeight hT g z.2) p

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_nn (p : ℝ × C(Time T,E)) : 0 ≤ weight hT g G p :=
  Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_sq (p : ℝ × C(Time T,E)) :
    weight hT g G p ^ 2 ≤ Wiener.terminalWeight hT ((2:ℝ) • g) p.2 := by
  rw [← Wiener.terminal_sq]
  by_cases hp : p ∈ G
  · simp [weight,hp]
  · simpa [weight,hp] using sq_nonneg (Wiener.terminalWeight hT g p.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_cont (hG : IsClosed G) : UpperSemicontinuous (weight hT g G) := by
  apply Coefficient.closed_weight_upperSemicontinuous hG
  · unfold Wiener.terminalWeight
    fun_prop
  · exact fun _ => Real.exp_nonneg _

theorem weight_integrable (hG : IsClosed G) :
    Integrable (fun w => weight hT g G (0,w)) (Wiener.window (Q.driver o M) T) := by
  have ha : MeasurableSet ((fun w => (0,w)) ⁻¹' G) :=
    hG.measurableSet.preimage (measurable_const.prodMk measurable_id)
  have he : (fun w => weight hT g G (0,w)) =
      ((fun w => (0,w)) ⁻¹' G).indicator (Wiener.terminalWeight hT g) := by
    funext w
    by_cases hw : (0,w) ∈ G <;> simp [weight,hw]
  rw [he]
  exact (Wiener.terminal_integrable _ hT g).indicator ha

omit [Fintype S] [MeasurableSpace E] [BorelSpace E] in
theorem weight_uniform (hm : ∀ i, Q.row M i = 0)
    {K : ℝ} (hk : ∀ i a, |((2:ℝ) • g) (M i a)| ≤ K) {B : ℝ} (hB : 0 < B)
    (hK : K ≤ B) (i : S) (d : ℝ) :
    (∫ w, weight hT g G (d,w) ^ 2 ∂(Q.sequenceLaw (T:=T) M i B : Measure C(Time T,E))) ≤
      Real.exp (T*K^2) := by
  refine le_trans ?_ (Q.endpoint_bound hm _ hT hB hK hk i)
  apply integral_mono (Q.distribution_integrable ..) (Q.distribution_integrable ..)
  exact fun w => weight_sq hT g G (d,w)

theorem weighted_upper (hm : ∀ i, Q.row M i = 0) (hG : IsClosed G)
    {δ : ℝ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) {m : ℝ}
    (hu : (∫ w, weight hT g G (0,w) ∂Wiener.window (Q.driver o M) T) < m) :
    ∀ᶠ B in atTop, ∀ i,
      (∫ w, weight hT g G (δ B,w) ∂(Q.sequenceLaw (T:=T) M i B : Measure C(Time T,E))) < m := by
  rw [eventually_all]
  intro i
  let K := ∑ p : S × A, |((2:ℝ) • g) (M p.1 p.2)|
  have hk (j a) : |((2:ℝ) • g) (M j a)| ≤ K :=
    single_le_sum (f:=fun p : S × A => |((2:ℝ) • g) (M p.1 p.2)|)
      (fun _ _ => abs_nonneg _) (mem_univ (j,a))
  apply eventually_iff_seq_eventually.mpr
  intro b hb
  let c (n : ℕ) := max (b n) (max K 1)
  have he : ∀ᶠ n in atTop, c n = b n := by
    filter_upwards [hb.eventually (eventually_ge_atTop (max K 1))] with n hn
    exact max_eq_left hn
  have hc : Tendsto c atTop atTop := hb.congr' (he.mono fun _ h => h.symm)
  have hlim := (Q.row_invariance o i M hm hT).comp hc
  have hbp (n : ℕ) : 0 < c n := lt_of_lt_of_le zero_lt_one
    ((le_max_right K 1).trans (le_max_right ..))
  have hbk (n : ℕ) : K ≤ c n := (le_max_left K 1).trans (le_max_right ..)
  have h := Coefficient.moving_weighted_upper hlim (hd.comp hc) (weight_cont hT g G hG)
    (weight_nn hT g G) (weight_integrable Q o M hT g G hG)
    (fun _ => Q.distribution_integrable ..) (fun _ => Q.distribution_integrable ..)
    (fun n => weight_uniform Q M hT g G hm hk (hbp n) (hbk n) i (δ (c n))) hu
  filter_upwards [he,h] with n hn hs
  rw [← hn]
  exact hs

end RenewableSelfRevision.Upper
