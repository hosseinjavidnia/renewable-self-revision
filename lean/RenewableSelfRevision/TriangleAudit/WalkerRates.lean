import RenewableSelfRevision.TriangleAudit.WalkerCounts
import RenewableSelfRevision.Triangle.Physical

/-!
# Ordered rates from the determinant route

A single comparison lemma handles both score conventions. No eigenvector
identity from the direct trigonometric surface calculation is invoked.
-/

noncomputable section
namespace RenewableSelfRevision.TriangleAudit
open Triangle Real Finset Filter Topology
open scoped Classical

variable {b n : ℕ}

theorem determinant_squeeze {d : Bool} {r : ℝ} {a : ℕ → ℝ} {f g : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 (log r))) (hf : Tendsto f (𝓝[>] 0) (𝓝 (log r)))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      0 < ((events b d ε n).card:ℝ) ∧ a n ≤ currentRate b d ε n)
    (hu : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 0 < n →
      0 < ((events b d ε n).card:ℝ) → currentRate b d ε n ≤ f ε + g ε/n) :
    CurrentLimit b d r := by
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      log r ≤ liminf (currentRate b d ε) atTop ∧
      liminf (currentRate b d ε) atTop ≤ limsup (currentRate b d ε) atTop ∧
      limsup (currentRate b d ε) atTop ≤ f ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1))]
      with ε he he'
    apply between ha (log_term _ (g ε)) ((hl ε he).mono fun _ h => h.2)
    filter_upwards [hl ε he,eventually_gt_atTop 0] with n hn hn'
    exact hu ε he he'.le n hn' hn.1
  refine ⟨fun ε he => (hl ε he).mono fun _ h => mass_pos h.1,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
      (hh.mono fun _ h => h.1.trans h.2.1) (hh.mono fun _ h => h.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
      (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2.1.trans h.2.2)

theorem determinant_first (hb : 0 < b) : CurrentLimit b false (factorA b) := by
  obtain ⟨c,hc,h⟩ := determinant_clean b
  obtain ⟨C,_,hC⟩ := determinant_upper hb
  have hf : Tendsto (fun q : ℝ => log (factorA b + q/2) - q*log q) (𝓝[>] 0)
      (𝓝 (log (factorA b))) := by
    have hu : ContinuousAt (fun q => log (factorA b + q/2)) 0 := by
      fun_prop (disch := simp [(factorA_pos hb).ne'])
    have hl := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simpa [mul_comm] using (hu.tendsto.mono_left nhdsWithin_le_nhds).sub hl
  refine determinant_squeeze (log_term _ (log c)) hf (g := fun q => log C - b*log q) ?_ hC
  intro ε he
  filter_upwards [window he b,eventually_gt_atTop 0] with n hn hn'
  exact log_lower hn' hc (factorA_pos hb)
    ((h n).trans (Nat.cast_le.mpr (card_le_card (clean_band b n hn))))

theorem determinant_second (hb : 0 < b) : CurrentLimit b true (factorB b) := by
  obtain ⟨c,C,hc,hC,h⟩ := determinant_live b
  let k := 2*log c - (2*b+1)*|log (4*factorB b)|
  refine determinant_squeeze (log_term₂ _ k) tendsto_const_nhds (g := fun _ => log C) ?_ ?_
  · intro ε he
    filter_upwards [eventually_ge_atTop (2*b),window he 1] with n hn hw
    have hp : (n-2*b)%2 ≤ 1 := by omega
    have hlen : n = 2*((n-2*b)/2)+2*b+(n-2*b)%2 := by omega
    exact paired_estimate hb hp hlen hc (h _).1 hw
  · intro ε _ _ n hn hpos
    exact log_upper hn hC (factorB_pos b) hpos
      ((Nat.cast_le.mpr (card_le_card (band_live ..))).trans (h n).2)

theorem determinant_rates (hb : 0 < b) (d : Bool) :
    let r := if d then factorB b else factorA b
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < mass (measured b d ε n) n) ∧
    Tendsto (fun ε => limsup (fun n => rate (measured b d ε n) n) atTop) (𝓝[>] 0) (𝓝 (log r)) ∧
    Tendsto (fun ε => liminf (fun n => rate (measured b d ε n) n) atTop) (𝓝[>] 0) (𝓝 (log r)) := by
  cases d
  · exact measured_limit (determinant_first hb)
  · exact measured_limit (determinant_second hb)

end RenewableSelfRevision.TriangleAudit

