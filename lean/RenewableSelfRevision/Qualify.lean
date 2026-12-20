import RenewableSelfRevision.HistoricalTransitionAudit.Law
import RenewableSelfRevision.HistoricalTransitionAudit.Disintegrate

/-! First entry followed by a measurable qualification test with the
remaining deadline. No inverse or finite post-entry generator is needed. -/
noncomputable section
namespace RenewableSelfRevision.Qualification
open Predictor Matrix MeasureTheory Set HistoricalTransitionAudit
open scoped ENNReal Classical

variable {S Y : Type} [Fintype S] [Fintype Y]
    {G : Matrix S S ℝ} {B : Matrix S Y ℝ} {i : S}
    {T : ℝ} {q : ℝ → Y → ℝ}

def score (q : ℝ → Y → ℝ) (T : ℝ) (y : Y) (t : ℝ) : ℝ≥0∞ :=
  (Iic T).indicator (fun u => ENNReal.ofReal (q (T-u) y)) t

omit [Fintype Y] in
theorem seen (hq : ∀ y, Measurable (fun s => q s y)) (T : ℝ) (y : Y) :
    Measurable (score q T y) :=
  ((hq y).comp (measurable_const.sub measurable_id)).ennreal_ofReal.indicator measurableSet_Iic

omit [Fintype Y] in
theorem positive (hk : Killed G) (hb : ∀ j y,0 ≤ B j y)
    (t : ℝ) (ht : 0 ≤ t) (i : S) (y : Y) :
    0 ≤ (flow G t * B) i y := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg ((hk.subkernel ht).nn _ _) (hb _ _)

omit [Fintype Y] in
theorem weighted (hk : Killed G) (hb : ∀ j y,0 ≤ B j y)
    (hq : ∀ y, Measurable (fun s => q s y))
    (h1 : ∀ s y,q s y ∈ Icc (0:ℝ) 1) (ht : 0 ≤ T) (y : Y) (i : S) :
    IntervalIntegrable (fun t => (flow G t * B) i y * q (T-t) y) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hc := Flux.continuous G B i y
  have hm : Measurable (fun t => q (T-t) y) := (hq y).comp (measurable_const.sub measurable_id)
  refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
    (hc.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  have hn := positive hk hb t h.1.le i y
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (h1 _ _).1)]
  exact mul_le_of_le_one_right hn (h1 _ _).2

theorem column (hk : Killed G) (hb : ∀ j y,0 ≤ B j y)
    (hq : ∀ y, Measurable (fun s => q s y))
    (h1 : ∀ s y,q s y ∈ Icc (0:ℝ) 1) (ht : 0 ≤ T) (y : Y)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hz : ∀ t < 0,ρ (Iic t)=0)
    (hh : ∀ t ≥ 0,ρ.real (Iic t) = flow (Flux.extended G B) t (.inl i) (.inr y)) :
    (∫⁻ t, score q T y t ∂ρ) =
      ENNReal.ofReal (∫ t in (0:ℝ)..T,(flow G t * B) i y * q (T-t) y) := by
  have hd := Flux.law (v:=fun j => B j y) (i:=i) hk (fun j => hb j y) hz
    (fun t h => (hh t h).trans (Flux.deadline G B t i y))
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (weighted hk hb hq h1 ht y i)
  rw [hd,lintegral_withDensity_eq_lintegral_mul _ (Flux.measured _ _ _) (seen hq T y),
    intervalIntegral.integral_of_le ht,ofReal_integral_eq_lintegral_ofReal hi]
  · have eq : Flux.density G i (fun j => B j y) * score q T y =
        (Iic T).indicator (fun t => Flux.density G i (fun j => B j y) t *
          ENNReal.ofReal (q (T-t) y)) := by
      funext t
      by_cases h : t ≤ T <;> simp [score,Set.indicator,h]
    rw [eq,lintegral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioi_inter_Iic]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact (ENNReal.ofReal_mul (positive hk hb t h.1.le i y)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact mul_nonneg (positive hk hb t h.1.le i y) (h1 _ _).1

variable {W : Type*} [MeasurableSpace W]

def slice (ν : Measure W) (time : W → ℝ) (tag : W → Y) (y : Y) :=
  (ν.restrict {w | tag w = y}).map time

instance finite (ν : Measure W) [IsFiniteMeasure ν] (time : W → ℝ) (tag : W → Y) (y : Y) :
    IsFiniteMeasure (slice ν time tag y) := by unfold slice;infer_instance

/-- Only the unweighted, target-specific first-entry CDF is required. -/
theorem qualified (hk : Killed G) (hb : ∀ j y,0 ≤ B j y)
    (hq : ∀ y, Measurable (fun s => q s y))
    (h1 : ∀ s y,q s y ∈ Icc (0:ℝ) 1) (ht : 0 ≤ T)
    (ν : Measure W) [IsFiniteMeasure ν] (time : W → ℝ) (tag : W → Y)
    (hm : Measurable time) (ha : ∀ y, MeasurableSet {w | tag w = y})
    (hz : ∀ y t, t < 0 → slice ν time tag y (Iic t)=0)
    (hh : ∀ y t, 0 ≤ t → (slice ν time tag y).real (Iic t) =
       flow (Flux.extended G B) t (.inl i) (.inr y)) :
    (∫⁻ w, score q T (tag w) (time w) ∂ν) =
      ENNReal.ofReal (∫ t in (0:ℝ)..T, ((flow G t * B) *ᵥ q (T-t)) i) := by
  let f (y : Y) := {w | tag w = y}.indicator (fun w => score q T y (time w))
  have hs (w : W) : score q T (tag w) (time w) = ∑ y, f y w := by
    symm
    rw [Finset.sum_eq_single (tag w)]
    · simp [f]
    · intro y _ h
      simp [f,Ne.symm h]
    · simp
  simp_rw [hs]
  rw [lintegral_finset_sum _ (f:=f) (fun y _ => ((seen hq T y).comp hm).indicator (ha y))]
  change _ = ENNReal.ofReal (∫ t in (0:ℝ)..T, ∑ y,(flow G t * B) i y * q (T-t) y)
  rw [intervalIntegral.integral_finset_sum (f:=fun y t => (flow G t * B) i y * q (T-t) y)
    (fun y _ => weighted hk hb hq h1 ht y i), ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro y _
    have hc := column hk hb hq h1 ht y (slice ν time tag y) (hz y) (hh y)
    rw [slice,lintegral_map (seen hq T y) hm] at hc
    unfold f
    rw [lintegral_indicator (ha y)]
    exact hc
  · intro y _
    exact intervalIntegral.integral_nonneg ht
      (fun t h => mul_nonneg (positive hk hb t h.1 i y) (h1 _ _).1)

open EntranceAudit ProbabilityTheory
/-- Compose live entry disintegration with the target-specific deadline CDF. -/
theorem remaining {Z Ω : Type*} [MetricSpace Z] [MeasurableSpace Z] [MeasurableSpace Ω]
    [PolishSpace Z] [BorelSpace Z] (P : Process Z Ω) (x : Z)
    {τ σ : Ω → ℝ≥0∞} (K : Kernel Z Ω) [IsMarkovKernel K]
    (hp : ∀ s, K s = P.law s) (hu : Measurable τ)
    (hs : (P.view x).Down τ) (hd : (P.view x).Down σ)
    (hk : Killed G) (hb : ∀ j y,0 ≤ B j y)
    (hq : ∀ y, Measurable (fun s => q s y))
    (h1 : ∀ s y,q s y ∈ Icc (0:ℝ) 1) (ht : 0 ≤ T)
    (tag : ℝ≥0∞ × Z → Y)
    (ha : ∀ y,MeasurableSet {w | tag w = y})
    (hz : ∀ y t, t < 0 → slice (entrance P x τ σ) (fun z => z.1.toReal) tag y (Iic t)=0)
    (hh : ∀ y t, 0 ≤ t → (slice (entrance P x τ σ) (fun z => z.1.toReal) tag y).real (Iic t) =
       flow (Flux.extended G B) t (.inl i) (.inr y))
    {f : (ℝ≥0∞ × Z) × Ω → ℝ≥0∞} (hf : Measurable f)
    (hscore : ∀ᵐ z ∂entrance P x τ σ,
      (∫⁻ w, f (z,w) ∂K z.2) = score q T (tag z) z.1.toReal) :
    (∫⁻ w in live τ σ, f (stamp P.Z τ w,shift P τ w) ∂P.law x) =
      ENNReal.ofReal (∫ t in (0:ℝ)..T, ((flow G t * B) *ᵥ q (T-t)) i) := by
   rw [integrate P x K hp hu hs hd hf]
   exact (lintegral_congr_ae hscore).trans (qualified hk hb hq h1 ht (entrance P x τ σ)
       (fun z => z.1.toReal) tag measurable_fst.ennreal_toReal ha hz hh)

end RenewableSelfRevision.Qualification
