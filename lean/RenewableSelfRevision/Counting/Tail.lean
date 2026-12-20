import RenewableSelfRevision.Counting.Restart

/-! The success count may be infinite. Costs include the last attempted
operation and need only be measurable and nonnegative. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure Ω) (K : ℕ → Kernel S S) (X : ℕ → Ω → S) (alive : ℕ → Set Ω)

def number (ω : Ω) : ℝ≥0∞ :=
  ∑' n, (alive (n+1)).indicator (fun _ => (1:ℝ≥0∞)) ω

namespace Restart
variable {μ K X alive} (h : Restart μ K X alive)
include h

theorem event (n : ℕ) : {ω | (n:ℝ≥0∞) ≤ number alive ω} = alive n := by
  ext ω
  let f (k : ℕ) := (alive (k+1)).indicator (fun _ => (1:ℝ≥0∞)) ω
  constructor
  · intro hn
    by_contra hb
    change (n:ℝ≥0∞) ≤ ∑' k, f k at hn
    have hu : 0 < n := Nat.pos_of_ne_zero (fun he => hb (by rw [he,h.start]; trivial))
    have ht (k) (hk : k ∉ Finset.range (n-1)) : f k = 0 := by
      have hh := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
      exact indicator_of_notMem (fun a => hb (h.next (by omega : n ≤ k+1) a)) _
    rw [tsum_eq_sum ht] at hn
    have hh : ∑ k ∈ Finset.range (n-1), f k ≤ ∑ _k ∈ Finset.range (n-1), (1:ℝ≥0∞) := by
      refine Finset.sum_le_sum fun k _ => ?_
      unfold f
      simp only [indicator]
      split <;> simp
    have hlt : (n:ℝ≥0∞) ≤ ↑(n-1:ℕ) := by simpa using hn.trans hh
    exact (Nat.not_le.mpr (by omega : n-1 < n)) (by exact_mod_cast hlt)
  · intro hn
    refine le_trans ?_ (ENNReal.sum_le_tsum (f:=f) (Finset.range n))
    have he (k) (hk : k ∈ Finset.range n) : f k = 1 :=
      indicator_of_mem (h.next (Finset.mem_range.mp hk) hn) _
    rw [Finset.sum_congr rfl he]
    simp

theorem tail (n : ℕ) :
    μ {ω | (n:ℝ≥0∞) ≤ number alive ω} = product K (μ.map (X 0)) n univ :=
  (congrArg μ (h.event n)).trans (h.probability n)

theorem expected :
    (∫⁻ ω, number alive ω ∂μ) = ∑' n, product K (μ.map (X 0)) (n+1) univ := by
  unfold number
  rw [lintegral_tsum (f:=fun n => (alive (n+1)).indicator (fun _ => (1:ℝ≥0∞)))
    (fun n => (measurable_const.indicator (h.active _)).aemeasurable)]
  exact tsum_congr fun n => (lintegral_indicator_one (h.active (n+1))).trans (h.probability _)

theorem cost (charge : ℕ → Ω → ℝ≥0∞) (c : ℕ → S → ℝ≥0∞)
    (hc : ∀ i, Measurable (charge i)) (hd : ∀ i, Measurable (c i))
    (hcond : ∀ i : ℕ, ∀ C : Set S, MeasurableSet C →
      (∫⁻ ω in alive i ∩ (X i ⁻¹' C), charge i ω ∂μ) =
      ∫⁻ ω in alive i ∩ (X i ⁻¹' C), c i (X i ω) ∂μ)
    (n : ℕ) :
    (∫⁻ ω, ∑ i ∈ Finset.range n, (alive i).indicator (charge i) ω ∂μ) =
      ∑ i ∈ Finset.range n, ∫⁻ s, c i s ∂product K (μ.map (X 0)) i := by
  rw [lintegral_finset_sum _ (f:=fun i => (alive i).indicator (charge i))
    (fun i _ => (hc i).indicator (h.active i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := hcond i univ MeasurableSet.univ
  rw [preimage_univ,inter_univ] at hu
  rw [lintegral_indicator (h.active i),← h.endpoints,endLaw,lintegral_map (hd i) (h.state _),hu]

end Restart
end RenewableSelfRevision.Counting
