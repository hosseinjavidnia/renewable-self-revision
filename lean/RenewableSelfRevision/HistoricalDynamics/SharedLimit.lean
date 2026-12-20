import RenewableSelfRevision.HistoricalDynamics.Critical
import Mathlib.Probability.StrongLaw

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Shared
open Set Filter Topology MeasureTheory ProbabilityTheory Real Finset

def product (m : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, m i

theorem finiteLaw (m : ℕ → ℝ) (hp : ∀ i, 0 < m i) (n : ℕ) :
    reaches ((List.range n).map m) =
      (∑ i ∈ range (n+1), (product m i)⁻¹)⁻¹ := by
  have hh (m : ℕ → ℝ) (k : ℕ) : product m (k+1) = m 0 * product (fun i => m (i+1)) k :=
    by simpa [product,mul_comm] using Finset.prod_range_succ' m k
  have hs (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x*y⁻¹/(1+x*y⁻¹)=(x⁻¹*y+1)⁻¹ := by
    field_simp
  induction n generalizing m with
  | zero => simp [reaches,product]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons,List.map_map,reaches]
    change m 0 * reaches ((List.range n).map (fun i => m (i+1))) /
      (1+m 0 * reaches ((List.range n).map (fun i => m (i+1)))) = _
    rw [ih _ (fun i => hp _),Finset.sum_range_succ' (fun i => (product m i)⁻¹) (n+1)]
    simp_rw [hh,mul_inv,← Finset.mul_sum]
    rw [show product m 0 = 1 by simp [product],inv_one]
    have hn : 0 < ∑ i ∈ range (n+1), (product (fun i => m (i+1)) i)⁻¹ := by
      exact Finset.sum_pos (fun i _ => inv_pos.mpr (Finset.prod_pos fun _ _ => hp _))
        (Finset.nonempty_range_iff.mpr (by omega))
    have hm := hp 0
    exact hs _ _ hm hn

theorem conditionalLimit {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) :
    (Summable f ∧ Tendsto (fun n => (∑ i ∈ range (n+1), f i)⁻¹) atTop
      (𝓝 (∑' i, f i)⁻¹) ∧ 0 < (∑' i, f i)⁻¹) ∨
    (¬Summable f ∧ Tendsto (fun n => (∑ i ∈ range (n+1), f i)⁻¹) atTop (𝓝 0)) := by
  by_cases h : Summable f
  · have hh := h.tsum_pos (fun i => (hf i).le) 0 (hf 0)
    exact Or.inl ⟨h,(h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).inv₀ hh.ne',
      inv_pos.mpr hh⟩
  have hu := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (hf i).le)).mp h
  exact Or.inr ⟨h,(hu.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop⟩

theorem almostSure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : ℕ → Ω → ℝ) (hp : ∀ ω i, 0 < m i ω)
    (hi : Integrable (fun ω => log (m 0 ω)) μ)
    (hindep : Pairwise (fun i j => IndepFun (fun ω => log (m i ω)) (fun ω => log (m j ω)) μ))
    (hident : ∀ i, IdentDistrib (fun ω => log (m i ω)) (fun ω => log (m 0 ω)) μ μ)
    (hu : 0 < ∫ ω, log (m 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, Summable (fun n => (product (fun i => m i ω) n)⁻¹) := by
  filter_upwards [strong_law_ae_real (fun i ω => log (m i ω)) hi hindep hident] with ω h
  apply positiveDrift _ (fun i => prod_pos (fun _ _ => hp _ _)) hu
  refine h.congr (fun n => ?_)
  rw [Real.log_prod (range n) (fun i => m i ω) (fun i _ => (hp ω i).ne')]

end RenewableSelfRevision.HistoricalDynamics.Shared
