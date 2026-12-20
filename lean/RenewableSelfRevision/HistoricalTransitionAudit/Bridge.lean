import RenewableSelfRevision.HistoricalTransitionAudit.Route
import RenewableSelfRevision.HistoricalTransitionAudit.Origin

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical ProbabilityTheory

variable {S Y X Ω : Type} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
    (P : Process X Ω) (x : X) (K : Kernel X Ω) {A D : Set X} {E : Set Ω}

def weightedTime (A D : Set X) (E : Set Ω) : Measure ℝ :=
  ((P.law x).restrict (witnessed P A D ⊤ E)).map (fun w => (P.hit A w).toReal)

instance finiteTime : IsFiniteMeasure (weightedTime P x A D E) := by
  unfold weightedTime
  infer_instance

variable (hm : Measurable (P.hit A))

include hm in
theorem timeZero (D : Set X) (E : Set Ω) (t : ℝ) (ht : t < 0) :
    weightedTime P x A D E (Iic t)=0 := by
  rw [weightedTime,Measure.map_apply hm.ennreal_toReal measurableSet_Iic]
  have he : (fun w => (P.hit A w).toReal) ⁻¹' Iic t = ∅ := by
    ext w
    exact iff_of_false (fun h => ht.not_ge (ENNReal.toReal_nonneg.trans h)) id
  rw [he,measure_empty]

include hm in
theorem timeEvent (D : Set X) (E : Set Ω) (t : ℝ) (ht : 0 ≤ t) :
    weightedTime P x A D E (Iic t)=P.law x (witnessed P A D (ENNReal.ofReal t) E) := by
  rw [weightedTime,Measure.map_apply hm.ennreal_toReal measurableSet_Iic,
    Measure.restrict_apply (hm.ennreal_toReal measurableSet_Iic)]
  congr 1
  ext w
  simp only [witnessed,live,mem_preimage,mem_setOf_eq,mem_inter_iff,mem_Iic,
    le_top,true_and]
  by_cases hu : P.hit A w < P.hit D w
  · rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt hu) ht]
    tauto
  simp [hu]

variable [Fintype S] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [PolishSpace X] [BorelSpace X]
    (hk : ∀ s,K s=P.law s) (hf : Measurable (P.hit D))
    (hs : (P.view x).Down (P.hit A)) (hd : (P.view x).Down (P.hit D))

def cell (A D : Set X) (tag : Ω → Y) (t : ℝ) (y : Y) :=
  {w | P.hit A w ≤ ENNReal.ofReal t ∧ tag w = y} ∩ live (P.hit A) (P.hit D)

include hm hk hf hs hd in
theorem weightedCDF (he : MeasurableSet E)
    {r : Y → ℝ} (hr : ∀ y,0 ≤ r y) {tag : Ω → Y} (htg : Measurable tag)
    (hu : ∀ᵐ w ∂(P.law x).restrict (live (P.hit A) (P.hit D)),
      K (P.Z w (P.hit A w).toReal) E = ENNReal.ofReal (r (tag w)))
    (G : Matrix S S ℝ) (B : Matrix S Y ℝ) (i : S)
    (hc : ∀ t ≥ 0,∀ y,(P.law x).real (cell P A D tag t y) =
      Predictor.flow (Flux.extended G B) t (.inl i) (.inr y))
    (t : ℝ) (ht : 0 ≤ t) :
    (weightedTime P x A D E).real (Iic t) =
       ∑ y,Predictor.flow (Flux.extended G B) t (.inl i) (.inr y)*r y := by
  let L := live (P.hit A) (P.hit D)
  let H (y) := {w | P.hit A w ≤ ENNReal.ofReal t ∧ tag w = y}
  have hh (y) : MeasurableSet (H y) :=
    (measurableSet_le hm measurable_const).inter (htg (measurableSet_singleton y))
  have hl : (weightedTime P x A D E) (Iic t) =
      ∑ y,ENNReal.ofReal (r y) * P.law x (cell P A D tag t y) := by
    rw [timeEvent P x hm D E t ht,atActivation P x K _ hk hm hf hs hd he]
    let f (y) := (H y).indicator (fun _ => ENNReal.ofReal (r y))
    have hg (y) : Measurable (f y) := measurable_const.indicator (hh y)
    calc
      _ = ∫⁻ w in L,∑ y,f y w ∂P.law x := by
        apply lintegral_congr_ae
        filter_upwards [hu] with w hw
        rw [Finset.sum_eq_single (tag w)]
        · simp only [f,H,Set.indicator,mem_setOf_eq,and_true,hw]
        · intro y _ hne
          exact Set.indicator_of_notMem (fun h => hne h.2.symm) _
        simp
      _ = _ := by
        rw [lintegral_finset_sum _ (fun y _ => hg y)]
        apply Finset.sum_congr rfl
        intro y _
        rw [show f y = _ from rfl,lintegral_indicator_const (hh y),
          Measure.restrict_apply (hh y)]
        rfl
  rw [measureReal_def,hl,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hr y),←measureReal_def,hc t ht y,mul_comm]
  exact fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end RenewableSelfRevision.HistoricalTransitionAudit
