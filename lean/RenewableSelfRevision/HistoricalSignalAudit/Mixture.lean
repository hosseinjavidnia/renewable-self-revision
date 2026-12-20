import RenewableSelfRevision.HistoricalSignalAudit.Arc
import RenewableSelfRevision.HistoricalSignalAudit.Bonds

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Mixture
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    {p a c u : ℝ} {ν : Measure S} {A : Set (S × ℝ)} {v : ℝ≥0}

def reference (S : Type*) [MeasurableSpace S] (p : ℝ) : Measure (S × ℝ) :=
  Measure.count.prod (volume.restrict (Ico 0 p))

def uniform (S : Type*) [MeasurableSpace S] [Fintype S] (p : ℝ) :=
  ENNReal.ofReal ((Fintype.card S : ℝ)*p)⁻¹ • reference S p

theorem normalized [Nonempty S] (hp : 0 < p) : IsProbabilityMeasure (uniform S p) where
  measure_univ := by
    rw [uniform,Measure.smul_apply,smul_eq_mul,reference,← Set.univ_prod_univ,
      Measure.prod_prod,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Measure.count_apply_finite _ (Set.finite_univ),Real.volume_Ico,sub_zero]
    have hc : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Set.Finite.toFinset_univ,Finset.card_univ,←ENNReal.ofReal_natCast,
      ←ENNReal.ofReal_mul hc.le,←ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem positive [Nonempty S] (hp : 0 < p) {J : Set ℝ}
    (j : S) (hj : MeasurableSet J) (hv : 0 < volume (J ∩ Ico 0 p)) :
    0 < uniform S p ({j} ×ˢ J) := by
  have hc : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [uniform,Measure.smul_apply,smul_eq_mul,reference,Measure.prod_prod,
    Measure.count_singleton,one_mul,Measure.restrict_apply hj]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hv.ne'

theorem lower (hp : 0 < p) (hv : 0 < v) (x : ℝ) (h : MeasurableSet A)
    (hl : ∀ z,c ≤ Circle.heat p v z)
    (ha : 0 ≤ a) (hm : ∀ j,ENNReal.ofReal a ≤ ν {j}) :
    ENNReal.ofReal (a*c)*reference S p A ≤
    ν.prod ((gaussianReal x v).map (toIcoMod hp 0)) A := by
  haveI : IsProbabilityMeasure ((gaussianReal x v).map (toIcoMod hp 0)) :=
    Measure.isProbabilityMeasure_map (Circle.wrapped hp).aemeasurable
  rw [reference,Measure.prod_apply h,Measure.prod_apply h,lintegral_fintype,
    lintegral_fintype,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hx : MeasurableSet (Prod.mk j ⁻¹' A) := (measurable_const.prodMk measurable_id) h
  rw [Measure.count_singleton,mul_one,Measure.restrict_apply hx,ENNReal.ofReal_mul ha,
    mul_assoc,mul_comm (ENNReal.ofReal a)]
  exact mul_le_mul' (Circle.bound hp hv x hx hl) (hm j)

theorem killed [Nonempty S] (hp : 0 < p) (hv : 0 < v) (x : ℝ) (h : MeasurableSet A)
    (hc : 0 ≤ c) (hl : ∀ z,c ≤ Circle.heat p v z)
    (ha : 0 ≤ a) (hm : ∀ j,ENNReal.ofReal a ≤ ν {j})
    {K : ℝ≥0∞}
    (hk : ENNReal.ofReal (exp (-u))*ν.prod ((gaussianReal x v).map (toIcoMod hp 0)) A ≤ K) :
    ENNReal.ofReal (exp (-u)*Fintype.card S*p*a*c)*uniform S p A ≤ K := by
  have hf : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_trans _ hk
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower hp hv x h hl ha hm) (zero_le (ENNReal.ofReal (exp (-u)))))
  rw [uniform,Measure.smul_apply,smul_eq_mul,←mul_assoc,
    ←ENNReal.ofReal_mul (by positivity),←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  have he : exp (-u)*Fintype.card S*p*a*c*((Fintype.card S : ℝ)*p)⁻¹ = exp (-u)*(a*c) := by
    field_simp
  rw [he]

end RenewableSelfRevision.HistoricalSignalAudit.Mixture
