import RenewableSelfRevision.Service.Uniform
import RenewableSelfRevision.Service.Ceiling

/-! Freeing a store at zero at each block is unnecessary even at singular
covariance. Identify the exponent of the partly unreflected box law. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov Markov.Law MeasureTheory Coefficient Lower Filter Topology
open scoped Classical
variable {κ ι E : Type*} [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ℓ : κ → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)

theorem confine :
    let f := Coefficient.partition ℓ L (0 : E →L[ℝ] ℝ)
    Tendsto (fun T => -Real.log (sectionSup (ℓ ∘ f) 0 L (reindex f (box κ)) T) / T)
      atTop (𝓝 (chi (ContinuousLinearMap.pi ℓ) L)) := by
  let f := Coefficient.partition ℓ L (0 : E →L[ℝ] ℝ)
  let H : E →L[ℝ] ℝ := 0
  let G := reindex f (box κ)
  have he : -chi (ContinuousLinearMap.pi ℓ) L = jointRate (ℓ ∘ f) L H G :=
    (trivial_price (ContinuousLinearMap.pi ℓ) L (V:=ℝ)).symm.trans
      (jointRate_reindex ℓ L f H (box κ))
  have h := box_geometry (κ:=κ)
  have hd := reindex_down f h.down
  have hn := reindex_nonneg f h.nn
  have hk := reindex_compact f h.compact
  have hb := reindex_box f h.box
  rw [pressure_infima_eq _ _ _ (partition_split ..) hd hn hk h.pos hb,sectionalRate] at he
  have hz (z : residual (ℓ ∘ f) L H) :
      priceMap (projectedMark (ℓ ∘ f) L H) z = 0 := by
    ext x
    simp [projectedMark,priceMap,H]
  have he2 : -chi (ContinuousLinearMap.pi ℓ) L = pressure (ℓ ∘ f) 0 L G := by
    refine he.trans ?_
    exact Eq.trans (iInf_congr fun z => congrArg (fun p => pressure (ℓ ∘ f) p L G) (hz z)) ciInf_const
  have ht := (pressure_tendsto (ℓ ∘ f) (0 : E →L[ℝ] ℝ) L hd hn hk.isClosed h.pos hb).neg
  simp only [neg_div]
  convert ht using 2
  rw [← he2,neg_neg]

end RenewableSelfRevision.Service
