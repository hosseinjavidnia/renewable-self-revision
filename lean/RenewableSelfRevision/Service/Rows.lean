import RenewableSelfRevision.Service.Chi
import RenewableSelfRevision.Join.Return

/-! No change of measure is needed on the accepted block alphabet at
zero mark. A one-row bound therefore gives an exact finite power. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov Markov.Law MeasureTheory Coefficient Lower Filter Topology Finset
open scoped Classical
variable {S A κ X E : Type*} [Fintype S] [Fintype A] [Fintype κ]
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Q : Law S A) (o : S) (M : S → A → E)
    (L : κ → S → A → List ℝ)
    {T : ℝ} (ht : 0 < T) (G : Set (X × C(Time T,E)))
    (update : X → C(Time T,E) → X)

theorem rows_lower (hm : ∀ i, Q.row M i = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (hG : IsOpen G) {c : ℝ} (hc : 0 < c)
    (hw : ∀ x, c ≤ tubeWeight Q o M ht G (0 : E →L[ℝ] ℝ) x 0) :
    ∀ᶠ C in atTop, ∀ s, c/2 ≤ ∑ v, massAt Q M L G C s v := by
  apply eventually_iff_seq_eventually.mpr
  intro b hb
  have hp := compact_price_transfer
    (μ := Q.limitLaw (T := T) M o) (μn := fun n i => Q.sequenceLaw (T := T) M i (b n))
    (fun i => (Q.row_invariance o i M hm ht.le).comp hb) hG
    (J := readMark ht.le (0 : E →L[ℝ] ℝ)) (by unfold readMark; fun_prop)
    (tube_integrable Q o M ht G _ hG) (fun _ _ _ _ => Q.distribution_integrable ..)
    (isCompact_singleton (x := (0 : ℝ))) (show 0 ≤ 3*c/4 by positivity)
    (by intro x z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact lt_of_lt_of_le (by linarith : 3*c/4 < c) (hw x))
  have hr := hb.eventually (row_approx Q M L ht.le G (0 : E →L[ℝ] ℝ) o hL ht hm
    one_pos (show 0 < c/4 by positivity))
  filter_upwards [hp,hr] with n hn hrn s
  have h := hrn s 0 (by simp)
  have he := hn s.1 s.2 0 (Set.mem_singleton 0)
  rw [show c/2 = 3*c/4-c/4 by ring]
  simpa only [blockMass,inner_zero_left,Real.exp_zero,mul_one] using
    (sub_le_sub he.le le_rfl).trans h

omit [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [Fintype κ] [Fintype S] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem power_lower {C ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : ∀ s, ρ ≤ ∑ v, massAt Q M L G C s v) (k : ℕ) (s : S × X) :
    ρ^k ≤ selected Q M L ht G (0 : E →L[ℝ] ℝ) update C 0 k s := by
  induction k generalizing s with
  | zero => simp [selected,windowMass]
  | succ k ih =>
    rw [pow_succ',selected,windowMass]
    refine le_trans (mul_le_mul_of_nonneg_right (hr s) (pow_nonneg hρ k)) ?_
    rw [sum_mul]
    refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (mass_nn ..)
    simpa [selected,markAt,readMark] using ih (Lower.next Q M C update s v)

end RenewableSelfRevision.Service
