import RenewableSelfRevision.HistoricalFieldClosure.Drift

/-! A lower bound on the joint event of a prescribed endpoint and an entire
bounded noise trajectory. The deterministic terminal displacement is arbitrary
inside a common box. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

open HistoricalFieldAudit
open scoped NNReal
namespace Noise
variable {ι : Type*} [Fintype ι] (m : ι → Mode) (B : ι → ℝ)

def limit (i : ι) := bridgeRadius m 1 B i + B i

def good : Set (ι → Path) :=
  {w | ∀ i, ∀ s : ℝ≥0, s ≤ 1 → |(m i).c s * w i ((m i).U s)| ≤ limit m B i}

theorem good_meas : MeasurableSet (good m B) := by
  simp only [good,setOf_forall]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const).measurableSet

def shiftedGood (b : ι → ℝ) : Set (ι → Path) :=
  {v | ∀ i, ∀ s : ℝ≥0, s ≤ 1 → |v i s-b i| ≤ limit m B i}

theorem shifted_meas (b : ι → ℝ) : MeasurableSet (shiftedGood m B b) := by
  simp only [shiftedGood,setOf_forall]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const).measurableSet

def z (w : ι → Path) (s : ℝ) (i : ι) := term (m i) (w i) s
omit [Fintype ι] in
@[fun_prop] theorem z_cont : Continuous (fun p : (ι → Path) × ℝ => z m p.1 p.2) := by
  unfold z term; fun_prop

omit [Fintype ι] in
theorem z_nn (w : ι → Path) (s : ℝ≥0) (i : ι) :
    z m w s i = (m i).c s * w i ((m i).U s) := by simp [z,term,Mode.c,attenuation]

def lower := ENNReal.ofReal (boxDensity m 1 B) * ENNReal.ofReal (3/4)

def event (b : ι → ℝ) (A : Set (ι → ℝ)) (p : (ι → ℝ) × (ι → Path)) : ℝ≥0∞ :=
    (shiftedGood m B b).indicator (fun _ => A.indicator (fun _ => 1) p.1) p.2

theorem event_meas {A : Set (ι → ℝ)} (hA : MeasurableSet A) (b : ι → ℝ) :
    Measurable (event m B b A) := by
    have e : event m B b A = (Prod.snd ⁻¹' shiftedGood m B b).indicator (fun p =>
        A.indicator (fun _ => 1) p.1) := by
      ext p
      by_cases h : p.2 ∈ shiftedGood m B b <;> simp [event,h,mem_preimage]
    rw [e]
    exact ((measurable_const.indicator hA).comp measurable_fst).indicator
      (measurable_snd (shifted_meas m B b))

theorem event_eq (b : ι → ℝ) (A : Set (ι → ℝ)) (ω : Wiener.Sample ι) :
      event m B b A ((fun i => (m i).endpoint 1 (ContinuousMap.const _ (b i)) (ω i)),fun i => (m i).shifted 1 (ContinuousMap.const _ (b i)) (ω i)) =
      (good m B).indicator (fun w => A.indicator (fun _ => 1) (b+z m w 1))
        (fun i => raw (ω i)) := by
    have hs : (fun i => (m i).shifted 1 (ContinuousMap.const _ (b i)) (ω i)) ∈ shiftedGood m B b ↔
        (fun i => raw (ω i)) ∈ good m B := by
      simp only [shiftedGood,good,mem_setOf_eq,Mode.shifted,ContinuousMap.const_apply,
        ContinuousMap.coe_mk,add_sub_cancel_left]
      constructor <;> intro h i s hs <;> specialize h i s hs <;>
        simpa [min_eq_left hs,Mode.Z,raw] using h
    have hz : (fun i => (m i).endpoint 1 (ContinuousMap.const _ (b i)) (ω i)) =
        b + z m (fun i => raw (ω i)) 1 := by
      ext i
      simpa only [NNReal.coe_one] using
        (show (m i).endpoint 1 (ContinuousMap.const _ (b i)) (ω i) = b i + z m (fun i => raw (ω i)) ((1:ℝ≥0):ℝ) i by
          rw [z_nn];rfl)
    by_cases h : (fun i => raw (ω i)) ∈ good m B
    · simp [event,hz,h,hs.mpr h]
    · simp [event,hz,h,mt hs.mp h]

theorem endpoint_eq {A : Set (ι → ℝ)} (hA : MeasurableSet A) (b : ι → ℝ) :
    ∫⁻ w in good m B, A.indicator (fun _ => 1) (b + z m w 1) ∂law ι =
    ∫⁻ y, joint m 1 (fun i => ContinuousMap.const _ (b i)) (event m B b A) y := by
  let F := event m B b A
  have hf := event_meas m B hA b
  have he := event_eq m B b A
  let d (i : ι) : Path := ContinuousMap.const _ (b i)
  have hZ : Measurable (fun w => b + z m w 1) := by
    unfold z term
    apply Continuous.measurable
    fun_prop
  have hg : Measurable (fun w => A.indicator (fun _ => (1:ℝ≥0∞)) (b+z m w 1)) :=
    (measurable_const.indicator hA).comp hZ
  rw [← lintegral_indicator (good_meas m B)]
  refine Eq.trans (raw_drivers.lintegral_comp (hg.indicator (good_meas m B))).symm ?_
  refine Eq.trans ?_ (weighted_density m 1 d zero_lt_one F hf)
  exact lintegral_congr_ae (Eventually.of_forall fun ω => (he ω).symm)

theorem endpoint_lower [Nonempty ι] {b : ι → ℝ} (hb : ∀ i, |b i| ≤ B i)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    lower m B * volume (A ∩ cube ι) ≤
      ∫⁻ w in good m B, A.indicator (fun _ => 1) (b + z m w 1) ∂law ι := by
  let F := event m B b A
  have hf := event_meas m B hA b
  let d (i : ι) : Path := ContinuousMap.const _ (b i)
  rw [endpoint_eq m B hA b]
  rw [← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral (A ∩ cube ι) (joint m 1 d F))
  refine setLIntegral_mono' (hA.inter (cube_meas ι)) (fun y hy => ?_)
  have hg' := joint_lower m 1 zero_lt_one (B:=B) (y:=y) d (fun i _ _ => hb i)
    (fun i => abs_le.mpr (hy.2 i (mem_univ i))) F hf (d:=1)
    (fun v hv => by
      have hh : v ∈ shiftedGood m B b := fun i s _ =>
        (abs_sub _ _).trans (add_le_add (hv i s) (hb i))
      simp [F,event,hh,hy.1])
  simpa only [lower,one_mul] using hg'

end Noise
end RenewableSelfRevision.HistoricalFieldClosure

