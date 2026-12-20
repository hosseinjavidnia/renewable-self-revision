import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Real MeasureTheory Finset

theorem entropyRest {S : Type*} (s : Finset S) (p : S → ℝ)
    (hp : ∀ i, 0 ≤ p i) {N : ℝ} (hn : 0 < N) (hc : (s.card : ℝ) = N) :
    ∑ i ∈ s, negMulLog (p i) ≤ negMulLog (∑ i ∈ s, p i) + (∑ i ∈ s, p i)*log N := by
  have hw : ∑ _i ∈ s, N⁻¹ = 1 := by simp [hc,hn.ne']
  have hh := concaveOn_negMulLog.le_map_sum (p := p) (w := fun _ => N⁻¹)
    (fun _ _ => inv_nonneg.mpr hn.le) hw (fun i _ => hp i)
  simp only [smul_eq_mul, ← Finset.mul_sum, negMulLog_mul] at hh
  have hx : negMulLog N⁻¹ = N⁻¹ * log N := by simp [negMulLog_def]
  rw [hx] at hh
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hn)
  linarith

theorem entropyAt {S : Type*} [Fintype S] (n : ℕ) (hn : 2 ≤ n)
    (hc : Fintype.card S = n) (p : S → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (a : S) :
    ∑ i, negMulLog (p i) ≤ qaryEntropy n (1 - p a) := by
  classical
  have hc' : ((univ.erase a).card : ℝ) = (n : ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, hc, Nat.cast_sub (by omega)]
    simp
  have hn' : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  have hh := entropyRest _ p hp hn' hc'
  have he : ∑ i ∈ univ.erase a, p i = 1 - p a :=
    eq_sub_of_add_eq ((sum_erase_add _ p (mem_univ a)).trans hs)
  rw [he] at hh
  rw [← sum_erase_add _ (fun i => negMulLog (p i)) (mem_univ a), qaryEntropy,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel]
  push_cast
  linarith

/-- Integrate against the law of (controller state, private random seed).
The independent seed preserves the conditional challenge distribution. -/
theorem information {S M : Type*} [Fintype S] [MeasurableSpace M] {ν : Measure M}
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 2 ≤ n) (hc : Fintype.card S = n)
    (p : M → S → ℝ) (a : M → S)
    (hp : ∀ x i, 0 ≤ p x i) (hs : ∀ x, ∑ i, p x i = 1)
    (hi : Integrable (fun x => ∑ i, negMulLog (p x i)) ν)
    (he : Integrable (fun x => 1 - p x (a x)) ν)
    (hq : Integrable (fun x => qaryEntropy n (1 - p x (a x))) ν)
    {ε : ℝ} (herr : (∫ x, (1 - p x (a x)) ∂ν) ≤ ε) (hε : ε ≤ 1 - 1/(n:ℝ)) :
    log n - qaryEntropy n ε ≤ log n - ∫ x, ∑ i, negMulLog (p x i) ∂ν := by
  have H (x : M) : 1 - p x (a x) ∈ Set.Icc (0:ℝ) 1 := by
    have hh := single_le_sum (f := p x) (fun i _ => hp x i) (mem_univ (a x))
    rw [hs] at hh
    exact ⟨sub_nonneg.mpr hh,sub_le_self _ (hp _ _)⟩
  have hp0 : 0 ≤ ∫ x, (1 - p x (a x)) ∂ν := integral_nonneg (fun x => (H x).1)
  apply sub_le_sub_left
  exact (integral_mono hi hq (fun x => entropyAt n hn hc (p x) (hp x) (hs x) (a x))).trans
    ((strictConcaveOn_qaryEntropy.concaveOn.le_map_integral
      qaryEntropy_continuous.continuousOn isClosed_Icc
      (Filter.Eventually.of_forall H) he hq).trans
     ((qaryEntropy_strictMonoOn hn).monotoneOn ⟨hp0, herr.trans hε⟩ ⟨hp0.trans herr,hε⟩ herr))

end RenewableSelfRevision.HistoricalDynamics
