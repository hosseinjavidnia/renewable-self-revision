import RenewableSelfRevision.EntranceAudit.Corridor
import Mathlib.MeasureTheory.Integral.Layercake
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

def goodEnd (B D : Set Y) := {w | P.hit B w < P.hit D w}

def success (x : Y) (B D : Set Y) :=
  ((P.law x).restrict (P.goodEnd B D)).map (fun w => (P.hit B w).toReal)

instance finite (x : Y) : IsFiniteMeasure (P.success x B D) := by
  unfold success
  infer_instance

theorem distribution (hb : MeasurableSet B) (x : Y) {A : Set ℝ} (ha : MeasurableSet A) :
    P.success x B D A = P.law x {w | (P.hit B w).toReal ∈ A ∧ P.hit B w < P.hit D w} := by
  have hm := (P.seen (μ:=(P.law x).restrict (P.goodEnd B D)) hb).aemeasurable.ennreal_toReal
  rw [success,Measure.map_apply_of_aemeasurable hm ha,
    Measure.restrict_apply₀ (hm.nullMeasurableSet_preimage ha)]
  rfl

theorem nonnegative (hb : MeasurableSet B) (x : Y) :
    ∀ᵐ t ∂P.success x B D, 0 ≤ t := by
  rw [success,ae_map_iff (P.seen (μ:=(P.law x).restrict (P.goodEnd B D))
    hb).aemeasurable.ennreal_toReal measurableSet_Ici]
  exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg

theorem count (hb : MeasurableSet B) (x : Y) :
    P.success x B D univ = P.law x (P.goodEnd B D) := by
  rw [P.distribution hb x MeasurableSet.univ]
  simp [goodEnd]

theorem cdf (hb : MeasurableSet B) (x : Y) {t : ℝ} (ht : 0 ≤ t) :
    P.success x B D (Iic t) = P.law x (P.result B D t) := by
  rw [P.distribution hb x measurableSet_Iic]
  congr 1
  ext w
  simp only [result,wins,mem_setOf_eq,mem_Iic]
  exact and_congr_left fun h => (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt h) ht).symm

theorem empty_face (hb : IsClosed B) {x : Y} {S : Set Y} (hs : Disjoint S B)
    (hi : ∀ᵐ w ∂P.law x, ∀ t, 0 ≤ t → ENNReal.ofReal t < P.hit D w → P.Z w t ∈ S) :
    P.success x B D univ = 0 := by
  rw [P.count hb.measurableSet x]
  suffices hh : ∀ᵐ w ∂P.law x, ¬ P.hit B w < P.hit D w by
    simpa only [not_not,goodEnd] using ae_iff.mp hh
  filter_upwards [hi] with w hw
  intro hh
  have hf := ne_top_of_lt hh
  have he := hw (P.hit B w).toReal ENNReal.toReal_nonneg
    (by rwa [ENNReal.ofReal_toReal hf])
  exact disjoint_left.mp hs he (reached hb (P.cad w) hf)

theorem tail (hb : MeasurableSet B) (x : Y) {t : ℝ} :
    P.success x B D (Ioi t) ≤ P.law x {w | ENNReal.ofReal t < P.hit D w} := by
  rw [P.distribution hb x measurableSet_Ioi]
  refine measure_mono fun w h => ?_
  exact lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal (show t ≤ (P.hit B w).toReal from
    le_of_lt h.1)).trans ENNReal.ofReal_toReal_le) h.2

theorem clock (hb : MeasurableSet B) (x : Y) {ω : ℝ} (hω : 0 < ω)
    (he : ∀ t : ℝ, 0 < t → P.law x {w | ENNReal.ofReal t < P.hit D w} ≤
      ENNReal.ofReal (Real.exp (-(ω*t)))) :
    (∫⁻ t, ENNReal.ofReal t ∂P.success x B D) ≤ ENNReal.ofReal (1/ω) := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hω) 0
  simp_rw [neg_mul] at hi
  have h := ReturnTime.discounted hω 1
  simp only [one_mul] at h
  rw [lintegral_eq_lintegral_meas_lt _ (P.nonnegative hb x) aemeasurable_id,
    ← h, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact setLIntegral_mono' measurableSet_Ioi fun t ht => (P.tail hb x).trans (he t ht)

theorem mean_bound (hb : IsClosed B) (hd : MeasurableSet D)
    (hD : ∀ x, (P.view x).Down (P.hit D)) {s : List ℝ} {q : List ℝ≥0∞}
    (h : P.Route B D U s q) {x : Y} (hx : x ∈ U) {ω : ℝ} (hω : 0 < ω)
    (he : ∀ t : ℝ, 0 < t → P.law x {w | ENNReal.ofReal t < P.hit D w} ≤
      ENNReal.ofReal (Real.exp (-(ω*t)))) :
    0 < P.success x B D univ ∧
    (∫⁻ t, ENNReal.ofReal t ∂P.success x B D) / P.success x B D univ ≤
      1 / (ENNReal.ofReal ω * q.prod) := by
  obtain ⟨ht,hp,ha⟩ := P.corridor hb hd hD h
  have hl := ha x hx
  rw [← P.cdf hb.measurableSet x ht] at hl
  have hu := hl.trans (measure_mono (subset_univ _))
  refine ⟨hp.trans_le hu,(ENNReal.div_le_div (P.clock hb.measurableSet x hω he) hu).trans ?_⟩
  rw [ENNReal.ofReal_div_of_pos hω,ENNReal.ofReal_one,div_eq_mul_inv,div_eq_mul_inv,
    div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hω).ne')
      (Or.inl ENNReal.ofReal_ne_top),mul_assoc]
end Process
end RenewableSelfRevision.EntranceAudit
