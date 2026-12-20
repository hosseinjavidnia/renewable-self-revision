import RenewableSelfRevision.HistoricalFamilyAudit.Establishment
import RenewableSelfRevision.HistoricalFamilyAudit.Resolvent

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Region
open Matrix MeasureTheory Set Real Finset Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S : Type} [Fintype S]
  {X : Type*} [TopologicalSpace X] {x : X}

theorem resolvent {G : X → Matrix S S ℝ} {v : X → S → ℝ}
    (hG : ContinuousAt G x) (hv : ContinuousAt v x)
    (hu : IsUnit (-G x).det) (i : S) :
    ContinuousAt (fun y => ((-G y)⁻¹ *ᵥ v y) i) x := by
  have hi : ContinuousAt (fun y => (-G y)⁻¹) x := by
    refine (continuousAt_matrix_inv (-G x) ?_).comp (f:=fun y => -G y) hG.neg
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu.ne_zero
  change ContinuousAt (fun y => ∑ j,(-G y)⁻¹ i j * v y j) x
  rw [ContinuousAt]
  apply tendsto_finset_sum
  intro j _
  apply Filter.Tendsto.mul
  · exact ((continuous_apply_apply i j).continuousAt).comp hi
  · exact (continuous_apply j).continuousAt.comp hv

theorem exampleRate {s d : ℝ} (hd : 0 < d) (hs : 1/2 < s) :
    1 < (55:ℝ)/21 ∧ 55/21 < value (10*d) (10*d) d s := by
  refine ⟨by norm_num,?_⟩
  have he : value (10*d) (10*d) d s = 110*s/21 := by
    unfold value
    field_simp
    ring
  rw [he]
  linarith

/-- Fixed upper discard bound D with strict slack, common thinning floor s,
and finitely many local regimes. -/
theorem neighborhood {J : Type*} [Finite J] {B G d₁ d₂ : X → ℝ} {D s : ℝ}
    {p : X → J → ℝ} {h : X → ℝ}
    (hb : ContinuousAt B x) (hg : ContinuousAt G x)
    (hd₁ : ContinuousAt d₁ x) (hd₂ : ContinuousAt d₂ x)
    (hp : ∀ j,ContinuousAt (fun y => p y j) x) (hh : ContinuousAt h x)
    (β : 0 < B x) (g : 0 < G x) (δ : 0 < D)
    (h₁ : d₁ x < D) (h₂ : d₂ x < D) (h₃ : ∀ j,s < p x j)
    (h₄ : 0 < h x) (h₅ : 1 < value (B x) (G x) D s) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, 0 < B y ∧ 0 < G y ∧
      d₁ y < D ∧ d₂ y < D ∧ (∀ j,s < p y j) ∧ 0 < h y ∧ 1 < value (B y) (G y) D s := by
  have hv : ContinuousAt (fun y => value (B y) (G y) D s) x := by
    unfold value
    exact ((continuousAt_const.mul hb).mul (hg.add continuousAt_const)).div
      (continuousAt_const.mul ((hb.add hg).add continuousAt_const)) (by dsimp; positivity)
  have he : ∀ᶠ y in 𝓝 x, 0 < B y ∧ 0 < G y ∧
      d₁ y < D ∧ d₂ y < D ∧ (∀ j,s < p y j) ∧ 0 < h y ∧ 1 < value (B y) (G y) D s := by
    exact (hb.eventually (lt_mem_nhds β)).and ((hg.eventually (lt_mem_nhds g)).and
      ((hd₁.eventually (gt_mem_nhds h₁)).and ((hd₂.eventually (gt_mem_nhds h₂)).and
      ((eventually_all.mpr (fun j => (hp j).eventually (lt_mem_nhds (h₃ j)))).and
      ((hh.eventually (lt_mem_nhds h₄)).and (hv.eventually (lt_mem_nhds h₅)))))))
  obtain ⟨U,hU,hopen,hx⟩ := mem_nhds_iff.mp he
  exact ⟨U,hopen,hx,fun _ hy => hU hy⟩

/-- Positive probability of an open region conditional on favorable topology.
The independent template factor ℓ is charged once. -/
theorem mixture [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    (p : X → ℝ≥0∞) (hp : Measurable p)
    (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) (pos : ∀ y ∈ U,0 < p y)
    {q l : ℝ≥0∞} (hq : 0 < q) (hl : 0 < l) :
    0 < q*l*(∫⁻ y,p y ∂μ) := by
  refine ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr ⟨hq,hl⟩,?_⟩
  rw [lintegral_pos_iff_support hp]
  exact (hU.measure_pos μ hne).trans_le (measure_mono fun y hy => (pos y hy).ne')

end RenewableSelfRevision.HistoricalFamilyAudit.Region
