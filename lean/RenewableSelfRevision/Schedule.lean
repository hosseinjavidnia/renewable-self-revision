import RenewableSelfRevision.HistoricalFieldRegular.All

/-!
# Physical identification of the precursor density in Section 63

The final declarations Schedule.Machine.schedule, Schedule.Machine.law and
Schedule.Machine.equation use a common version of each density. Finite lists
of jump times use one unit coordinate per interarrival fraction. The Jacobian
is the product of the remaining durations. The bridge and the schedule are
integrated before any conditioning on the observed phase.

This file can be compiled as RenewableSelfRevision.Schedule in the supporting project.
-/

/-! ## Affine -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000

def τ : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure τ := ⟨by simp [τ,Real.volume_Ioc]⟩
abbrev Run (n : ℕ) := Fin n → ℝ
def cube (n : ℕ) := Measure.pi fun _ : Fin n => τ
instance (n : ℕ) : IsProbabilityMeasure (cube n) := by unfold cube; infer_instance

def clip (v : ℝ) := min 1 (max 0 v)
@[fun_prop] theorem clip_cont : Continuous clip := by unfold clip; fun_prop
theorem clip_id {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) : clip u = u :=
  (congrArg (min 1) (max_eq_right hu.1.le)).trans (min_eq_right hu.2)

def cross (s t u : ℝ) := (t-s)*clip u + s
theorem between {s t : ℝ} (h : s ≤ t) (u : ℝ) : cross s t u ∈ Icc s t := by
  have hd := sub_nonneg.mpr h
  have hz : 0 ≤ clip u := le_min zero_le_one (le_max_left ..)
  have he : clip u ≤ 1 := min_le_left ..
  exact ⟨le_add_of_nonneg_left (mul_nonneg hd hz),by
    unfold cross; linarith [mul_le_of_le_one_right hd he]⟩

theorem affine {s t : ℝ} (h : s ≤ t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in Ioc s t, f y) =
      ∫⁻ u, ENNReal.ofReal (t-s) * f (cross s t u) ∂τ := by
  rcases h.eq_or_lt with rfl|hs
  · simp
  have hd := sub_pos.mpr hs
  have hg : Measurable (fun u : ℝ => (t-s)*u+s) := by fun_prop
  have hm : ENNReal.ofReal (t-s) •
      Measure.map (fun x : ℝ => (t-s)*x+s) volume = volume := by
    have q := congrArg (Measure.map (fun z : ℝ => z+s)) (Real.smul_map_volume_mul_left hd.ne')
    rw [Measure.map_smul,Measure.map_map (by fun_prop) (by fun_prop),abs_of_pos hd,
      map_add_right_eq_self] at q
    exact q
  have he : (fun x : ℝ => (t-s)*x+s) ⁻¹' Ioc s t = Ioc 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioc]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨pos_of_mul_pos_right (by linarith : 0 < (t-s)*x) hd.le,
        le_of_mul_le_mul_left (by linarith : (t-s)*x ≤ (t-s)*1) hd⟩
    · rintro ⟨a,b⟩
      exact ⟨by linarith [mul_pos hd a],by linarith [mul_le_of_le_one_right hd.le b]⟩
  conv_lhs => rw [← hm]
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    setLIntegral_map measurableSet_Ioc hf hg,he,← lintegral_const_mul _ (show Measurable (fun x => f ((t-s)*x+s)) from hf.comp hg)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [cross,clip_id hu]

theorem affine_real {s t : ℝ} (h : s ≤ t) (f : ℝ → ℝ) :
    (∫ y in Ioc s t, f y) = (t-s) * ∫ u, f (cross s t u) ∂τ := by
  have q := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) f (t-s) s
  rw [mul_zero,zero_add,mul_one,sub_add_cancel,intervalIntegral.integral_of_le h,
    intervalIntegral.integral_of_le zero_le_one,smul_eq_mul] at q
  rw [← q]
  refine congrArg ((t-s) * ·) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [cross,clip_id hu]

def tail {n : ℕ} (u : Run (n+1)) (i : Fin n) := u i.succ

theorem cube_split (n : ℕ) {f : ℝ → Run n → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ u, f (u 0) (tail u) ∂cube (n+1)) = ∫⁻ v, ∫⁻ u, f v u ∂cube n ∂τ := by
  have hm := measurePreserving_piFinSuccAbove (α:=fun _ : Fin (n+1) => ℝ)
    (fun _ => τ) 0
  have he := hm.lintegral_comp hf
  rw [lintegral_prod _ hf.aemeasurable] at he
  simpa [MeasurableEquiv.piFinSuccAbove,Function.uncurry,tail,cube] using he

end RenewableSelfRevision.Schedule
end

/-! ## Frames -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)

def mean (p : B) (t : ℝ) (i : ι) :=
  Noise.attenuation (m i) (t-p.1) * (p.2.2.2 i + c p.2.1 i / (m i).a) - c p.2.1 i / (m i).a

def env (p : B) (t : ℝ) := b.step (t-p.1) p.2.2.1

def next (p : B) (t : ℝ) : B := (t,C.go p.2.1,env b p t,mean m c p t)
def lost (p : B) (t : ℝ) : B := (t,C.loss p.2.1,env b p t,mean m c p t)

def rate (p : B) (z : Z) (t : ℝ) :=
  C.k p.2.1 * G.read (env b p t,mean m c p t + z t)
def hold (p : B) (z : Z) (t : ℝ) :=
  exp (-(∫ u in Ioc p.1 t, rate C G b m c p z u + C.ω p.2.1))

def last : (n : ℕ) → B → ℝ → Run n → V
  | 0, p, T, _ => mean m c p T
  | n+1, p, T, u => last n (next C b m c p (cross p.1 T (u 0))) T (tail u)

def mass : (n : ℕ) → B → ℝ → Run n → Z → ℝ
  | 0, p, T, _, z => hold C G b m c p z T
  | n+1,p,T,u,z =>
    let t := cross p.1 T (u 0)
    ((T-p.1)* (hold C G b m c p z t * rate C G b m c p z t)) *
      mass n (next C b m c p t) T (tail u) z

omit [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I] [Fintype I]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype ι] in
theorem rate_nonneg (p : B) (z : Z) (t : ℝ) : 0 ≤ rate C G b m c p z t :=
  mul_nonneg (C.hk _) (G.bounds _).1

omit [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I] [Fintype I]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype ι] in
theorem mass_nonneg (n : ℕ) (p : B) {T : ℝ} (h : p.1 ≤ T) (u : Run n) (z : Z) :
    0 ≤ mass C G b m c n p T u z := by
  induction n generalizing p with
  | zero => exact (exp_pos _).le
  | succ n ih =>
    rw [mass]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (exp_pos _).le
      (rate_nonneg ..))) (ih _ (between h (u 0)).2 _)

def atFrame (p : B) (w : Ω₀) : H :=
  ((p.1,w),p.2.1,p.2.2.1,p.2.2.2 + Noise.z m w p.1)

theorem advance (p : B) (w : Ω₀) (t : ℝ) :
    (L).advance (atFrame m p w) t =
      ((t,w),p.2.1,env b p t,mean m c p t + Noise.z m w t) := by
  change ((t,w),p.2.1,env b p t,fun i => Noise.move (m i) (c p.2.1 i) (w i) p.1 t
    (p.2.2.2 i + Noise.z m w p.1 i)) = _
  congr 3
  ext i
  simp [Noise.move,mean,Noise.z]
  ring

theorem residual (p : B) (w : Ω₀) (t : ℝ) :
    (L).R (atFrame m p w) t = hold C G b m c p (Noise.z m w) t := by
  unfold Interlace.R hold Interlace.intensity
  simp_rw [advance]
  rfl

theorem decide_step (p : B) (w : Ω₀) (t : ℝ) {f : H → ℝ≥0∞} (hf : Measurable f) :
    (L).p (atFrame m p w) t *
      (∫⁻ y, f y ∂(L).mark ((L).advance (atFrame m p w) t)) =
      ENNReal.ofReal (hold C G b m c p (Noise.z m w) t) *
        (ENNReal.ofReal (rate C G b m c p (Noise.z m w) t) *
          f (atFrame m (next C b m c p t) w) +
        ENNReal.ofReal (C.ω p.2.1) * f (atFrame m (lost C b m c p t) w)) := by
  rw [Interlace.p,Interlace.intensity,residual,advance,ENNReal.ofReal_mul (show 0 ≤ hold C G b m c p (Noise.z m w) t from (exp_pos _).le),
    mul_assoc,(S).mark_test _ _ _ hf]
  exact congrArg (ENNReal.ofReal (hold C G b m c p (Noise.z m w) t) * ·) ((M).intensity (p.2.1,env b p t,mean m c p t + Noise.z m w t)
    (show Measurable (fun y => f ((t,w),y)) from hf.comp (measurable_const.prodMk measurable_id)))

end RenewableSelfRevision.Schedule
end

/-! ## Curves -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I]
    [DiscreteTopology I]  [TopologicalSpace X]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)

variable {Y : Type*} [TopologicalSpace Y] {p : Y → ℝ × State I X ι} {t : Y → ℝ} {z : Y → ℝ → ι → ℝ}

theorem mean_cont (hp : Continuous p) (ht : Continuous t) :
    Continuous (fun x => mean m c (p x) (t x)) := by
  have hc : Continuous c := continuous_of_discreteTopology
  unfold mean
  fun_prop

theorem next_cont (hp : Continuous p) (ht : Continuous t) :
    Continuous (fun x => next C b m c (p x) (t x)) := by
  exact ht.prodMk ((((show Continuous C.go from continuous_of_discreteTopology).comp
    hp.snd.fst)).prodMk ((b.joint.comp ((ht.sub hp.fst).prodMk hp.snd.snd.fst)).prodMk
      (mean_cont m c hp ht)))

theorem rate_cont (hp : Continuous p) (ht : Continuous t) (hz : Continuous (Function.uncurry z)) :
    Continuous (fun x => rate C G b m c (p x) (z x) (t x)) :=
  ((show Continuous C.k from continuous_of_discreteTopology).comp hp.snd.fst).mul
    (G.hc.comp ((b.joint.comp ((ht.sub hp.fst).prodMk hp.snd.snd.fst)).prodMk
      ((mean_cont m c hp ht).add (hz.comp (continuous_id.prodMk ht)))))

theorem hold_cont (hp : Continuous p) (ht : Continuous t) (hz : Continuous (Function.uncurry z)) :
    Continuous (fun x => hold C G b m c (p x) (z x) (t x)) := by
  let f (x : Y) (v : ℝ) := rate C G b m c (p x) (z x) v + C.ω (p x).2.1
  have hf : Continuous (Function.uncurry f) :=
    (rate_cont C G b m c (z:=fun w : Y × ℝ => z w.1) (hp.comp continuous_fst)
      continuous_snd (hz.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).add
        ((show Continuous C.ω from continuous_of_discreteTopology).comp
          (hp.snd.fst.comp continuous_fst))
  let a (x) := min (p x).1 (t x)
  have he (x) : hold C G b m c (p x) (z x) (t x) =
      exp (-((∫ u in (0:ℝ)..t x, f x u) - ∫ u in (0:ℝ)..a x, f x u)) := by
    have hc : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    rcases le_total (p x).1 (t x) with h|h
    · simp only [a,min_eq_left h,intervalIntegral.integral_of_le h];rfl
    · simp [hold,a,min_eq_right h,Ioc_eq_empty (not_lt.mpr h)]
  rw [funext he]
  exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    hf ht).sub (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hf (hp.fst.min ht))).neg.rexp

theorem curves (n : ℕ) {u : Y → Run n} (hp : Continuous p) (ht : Continuous t)
    (hu : Continuous u) (hz : Continuous (Function.uncurry z)) :
    Continuous (fun x => last C b m c n (p x) (t x) (u x)) ∧
    Continuous (fun x => mass C G b m c n (p x) (t x) (u x) (z x)) := by
  induction n generalizing p with
  | zero => exact ⟨mean_cont m c hp ht,hold_cont C G b m c hp ht hz⟩
  | succ n ih =>
    have hv : Continuous (fun x => cross (p x).1 (t x) (u x 0)) := by unfold cross; fun_prop
    have hr : Continuous (fun x => tail (u x)) := by unfold tail; fun_prop
    obtain ⟨hl,hh⟩ := ih (next_cont C b m c hp hv) hr
    exact ⟨hl,((ht.sub hp.fst).mul ((hold_cont C G b m c hp hv hz).mul
      (rate_cont C G b m c hp hv hz))).mul hh⟩

end RenewableSelfRevision.Schedule
end

/-! ## Chain -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)

structure Chain (j : I) (d : I → Option ℕ) : Prop where
  target : ∀ i, d i = some 0 ↔ i = j
  forward : ∀ i n, d (C.go i) = some n ↔ d i = some (n+1)
  loss : ∀ i, d (C.loss i) = none ∨ C.ω i = 0

def test (j : I) (A : Set V) : Set E := {x | x.2.2 ∈ A} ∩ {x | x.1 = j}

omit  [Fintype I] [TopologicalSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] in
theorem test_meas (j : I) {A : Set V} (ha : MeasurableSet A) :
    MeasurableSet (test (X:=X) j A) :=
  ((measurable_snd.comp measurable_snd) ha).inter (measurable_fst (measurableSet_singleton _))

def part (j : I) (A : Set V) (w : Ω₀) (T : ℝ) (n : ℕ) (p : B) :=
   (L).sector T n (atFrame m p w) (Prod.snd ⁻¹' test j A)

variable {j : I} {d : I → Option ℕ} (h : Chain C j d)
    {A : Set (ι → ℝ)} (ha : MeasurableSet A) (w : ι → Path) (T : ℝ)

include ha in
theorem split (n : ℕ) (p : B) :
  part C G b m c j A w T (n+1) p = ∫⁻ t in Ioc p.1 T,
    ENNReal.ofReal (hold C G b m c p (Noise.z m w) t) *
      (ENNReal.ofReal (rate C G b m c p (Noise.z m w) t) *
        part C G b m c j A w T n (next C b m c p t) +
       ENNReal.ofReal (C.ω p.2.1) * part C G b m c j A w T n (lost C b m c p t)) := by
  have hm : MeasurableSet ((Prod.snd : H → E) ⁻¹' test j A) := measurable_snd (test_meas j ha)
  rw [part,Interlace.sector_succ,Kernel.comp_apply' _ _ _ hm,
    Interlace.first_test _ _ _ (((L).sector T n).measurable_coe hm)]
  exact lintegral_congr_ae (Eventually.of_forall fun t =>
    decide_step C G b m c p w t (((L).sector T n).measurable_coe hm))

include ha h in
theorem absent (n : ℕ) (p : B) (hp : d p.2.1 ≠ some n) :
    part C G b m c j A w T n p = 0 := by
  induction n generalizing p with
  | zero =>
    rw [part,Interlace.sector,Interlace.iter,Kernel.comp_id,
      Interlace.silent_event _ _ _ (measurable_snd (test_meas j ha)),advance,
      indicator_of_notMem,mul_zero]
    exact fun hx => hp ((h.target _).mpr hx.2)
  | succ n ih =>
    rw [split C G b m c ha]
    have hn (t) := ih (next C b m c p t) (mt (h.forward _ n).mp hp)
    rcases h.loss p.2.1 with hd|hd
    · have he (t) := ih (lost C b m c p t)
        (show d (C.loss p.2.1) ≠ some n by rw [hd]; simp)
      simp [hn,he]
    · simp [hn,hd]

include ha h in
theorem step (n : ℕ) (p : B) :
    part C G b m c j A w T (n+1) p =
      ∫⁻ t in Ioc p.1 T,
       ENNReal.ofReal (hold C G b m c p (Noise.z m w) t * rate C G b m c p (Noise.z m w) t) *
        part C G b m c j A w T n (next C b m c p t) := by
  rw [split C G b m c ha]
  refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [ENNReal.ofReal_mul (show 0 ≤ hold C G b m c p (Noise.z m w) t from (exp_pos _).le),mul_assoc]
  rcases h.loss p.2.1 with hd|hd
  · rw [absent C G b m c h ha w T n (lost C b m c p t)
        (show d (C.loss p.2.1) ≠ some n by rw [hd]; simp), mul_zero,add_zero]
  · simp [hd]

end RenewableSelfRevision.Schedule
end

/-! ## Exact -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)

omit [Fintype ι] in
theorem raw_cont {Y : Type*} [TopologicalSpace Y] {w : Y → Ω₀} {s : Y → ℝ}
    (hw : Continuous w) (hs : Continuous s) :
    Continuous (fun x => Noise.z m (w x) (s x)) := by
  unfold Noise.z Noise.term; fun_prop

def payoff (n : ℕ) (p : B) (T : ℝ) (A : Set V) (w : Ω₀) (u : Run n) :=
  ENNReal.ofReal (mass C G b m c n p T u (Noise.z m w)) *
    A.indicator (fun _ => 1) (last C b m c n p T u + Noise.z m w T)

variable {j : I} {d : I → Option ℕ} (h : Chain C j d)
    {A : Set (ι → ℝ)} (ha : MeasurableSet A)

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] in
include ha in
theorem pay_meas (n : ℕ) (p : B) (T : ℝ) :
    Measurable (Function.uncurry (payoff C G b m c n p T A)) := by
  obtain ⟨hl,hm⟩ := curves C G b m c (p:=fun _ : Ω₀ × Run n => p)
    (t:=fun _ => T) (z:=fun x => Noise.z m x.1) n continuous_const
    continuous_const continuous_snd
    (raw_cont m (continuous_fst.comp continuous_fst) continuous_snd)
  exact hm.measurable.ennreal_ofReal.mul ((measurable_const.indicator ha).comp
    (hl.add (raw_cont m (s:=fun _ => T) continuous_fst continuous_const)).measurable)

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] in
include ha in
theorem pay_step (n : ℕ) (p : B) {T : ℝ} (ht : p.1 ≤ T) (w : Ω₀) :
    (∫⁻ u, payoff C G b m c (n+1) p T A w u ∂cube (n+1)) =
      ∫⁻ t in Ioc p.1 T,
       ENNReal.ofReal (hold C G b m c p (Noise.z m w) t * rate C G b m c p (Noise.z m w) t) *
        ∫⁻ u, payoff C G b m c n (next C b m c p t) T A w u ∂cube n := by
  let r (t : ℝ) := hold C G b m c p (Noise.z m w) t * rate C G b m c p (Noise.z m w) t
  let f (t : ℝ) := payoff C G b m c n (next C b m c p t) T A w
  have hz : Continuous (Function.uncurry (fun _ : ℝ => Noise.z m w)) :=
    raw_cont m (w:=fun _ => w) continuous_const continuous_snd
  have hr : Measurable r := ((hold_cont C G b m c (p:=fun _ => p) continuous_const continuous_id hz).mul
    (rate_cont C G b m c (p:=fun _ => p) continuous_const continuous_id hz)).measurable
  have hf : Measurable (Function.uncurry f) := by
    obtain ⟨hl,hm⟩ := curves C G b m c (p:=fun x : ℝ × Run n => next C b m c p x.1)
      (t:=fun _ => T) (z:=fun _ => Noise.z m w) n
      (next_cont C b m c (p:=fun _ => p) continuous_const continuous_fst)
      continuous_const continuous_snd
      (raw_cont m (w:=fun _ => w) continuous_const continuous_snd)
    exact hm.measurable.ennreal_ofReal.mul ((measurable_const.indicator ha).comp
      (hl.add (continuous_const (y:=Noise.z m w T))).measurable)
  have hc : Measurable (cross p.1 T) := (show Continuous (cross p.1 T) by
    unfold cross; fun_prop).measurable
  let g (v : ℝ) (u : Run n) :=
    ENNReal.ofReal (T-p.1) * (ENNReal.ofReal (r (cross p.1 T v)) * f (cross p.1 T v) u)
  have hg : Measurable (Function.uncurry g) :=
    measurable_const.mul (((hr.comp (hc.comp measurable_fst)).ennreal_ofReal).mul
      (hf.comp ((hc.comp measurable_fst).prodMk measurable_snd)))
  refine Eq.trans ?_ ((cube_split n hg).trans ?_)
  · refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
    have hx : 0 ≤ r (cross p.1 T (u 0)) := mul_nonneg (exp_pos _).le (rate_nonneg ..)
    simp only [payoff,mass,last,g]
    change ENNReal.ofReal ((T-p.1) * r (cross p.1 T (u 0)) * _) * _ = _
    rw [ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr ht) hx),
      ENNReal.ofReal_mul (sub_nonneg.mpr ht),mul_assoc,mul_assoc]
    rfl
  · have hi : Measurable (fun t => ENNReal.ofReal (r t) * ∫⁻ u, f t u ∂cube n) :=
      hr.ennreal_ofReal.mul hf.lintegral_prod_right
    refine Eq.trans ?_ (affine ht hi).symm
    refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
    have hu : Measurable (f (cross p.1 T v)) := hf.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_const_mul _ (measurable_const.mul hu)).trans
      (congrArg (_ * ·) (lintegral_const_mul _ hu))

include ha h in
theorem exact_count (n : ℕ) (p : B) (hp : d p.2.1 = some n)
    {T : ℝ} (ht : p.1 ≤ T) (w : Ω₀) :
    part C G b m c j A w T n p =
      ∫⁻ u, payoff C G b m c n p T A w u ∂cube n := by
  induction n generalizing p with
  | zero =>
    rw [part,Interlace.sector,Interlace.iter,Kernel.comp_id,
      Interlace.silent_event _ _ _ (measurable_snd (test_meas j ha)),advance,
      lintegral_unique,measure_univ,mul_one,Interlace.W,residual]
    simp only [payoff,mass,last]
    by_cases hv : mean m c p T + Noise.z m w T ∈ A
    · rw [indicator_of_mem hv,indicator_of_mem]
      exact ⟨hv,(h.target _).mp hp⟩
    · rw [indicator_of_notMem hv,indicator_of_notMem]
      exact fun hh => hv hh.1
  | succ n ih =>
    rw [step C G b m c h ha,pay_step C G b m c ha n p ht]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hu
    exact congrArg (_ * ·) (ih (next C b m c p t) ((h.forward _ n).mpr hp) hu.2)

end RenewableSelfRevision.Schedule
end

/-! ## Average -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)

theorem average {j : I} {d : I → Option ℕ} (h : Chain C j d)
    {A : Set V} (ha : MeasurableSet A) (x : E) (n : ℕ) (hx : d x.1 = some n)
    {T : ℝ} (ht : 0 ≤ T) :
    Reaction.law C G b m c x j T A =
      ∫⁻ u, ∫⁻ w, payoff C G b m c n (0,x) T A w u ∂Noise.law ι ∂cube n := by
  let R := test (X:=X) j A
  have hr : MeasurableSet R := test_meas _ ha
  have hf : Measurable (R.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hr
  have e := (S).P_test (Noise.law ι) T x hf
  have he (z : H) : R.indicator (fun _ => (1:ℝ≥0∞)) z.2 =
      (Prod.snd ⁻¹' R).indicator (fun _ => (1:ℝ≥0∞)) z := rfl
  simp_rw [(S).conditional_test _ _ _ hf,he] at e
  simp only [lintegral_indicator hr,lintegral_indicator (measurable_snd hr),
    lintegral_const,one_mul,Measure.restrict_apply_univ] at e
  have hm : Measurable (fun z : E => z.2.2) := measurable_snd.comp measurable_snd
  rw [Reaction.law,Measure.map_apply hm ha,Measure.restrict_apply (hm ha)]
  refine e.trans (Eq.trans ?_ (lintegral_lintegral_swap (pay_meas C G b m c ha n (0,x) T).aemeasurable))
  refine lintegral_congr_ae ?_
  filter_upwards [Cycle.origin m] with w hw
  refine Eq.trans ?_ (exact_count C G b m c h ha n (0,x) hx ht w)
  have heq : (((0:ℝ),w),x) = atFrame m (0,x) w := by simp [atFrame,hw]
  rw [heq,Interlace.total,Kernel.sum_apply' _ _ (measurable_snd hr)]
  refine tsum_eq_single n (fun k hkn => absent C G b m c h ha w T k (0,x) ?_)
  exact fun hk => hkn (Option.some.inj (hk.symm.trans hx))

end RenewableSelfRevision.Schedule
end

/-! ## Pins -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] (m : ι → Mode)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)

def η (T : ℝ≥0) (a y : V) (w : Ω₀) (s : ℝ) (i : ι) :=
  let v := min s.toNNReal T
  (m i).c v * w i ((m i).U v) + (m i).coeff T v * (y i - a i)

def pins (T : ℝ≥0) (w : Ω₀) (i : ι) : Path :=
  ⟨fun u => w i (min u ((m i).U T)) -
     ((min u ((m i).U T) : ℝ≥0) : ℝ) / ↑((m i).U T) * w i ((m i).U T), by fun_prop⟩

omit [Fintype ι] in
theorem pins_cont {Y : Type*} [TopologicalSpace Y] {T : Y → ℝ≥0} {w : Y → Ω₀}
    (ht : Continuous T) (hw : Continuous w) (hp : ∀ x, 0 < T x) :
    Continuous (fun x => pins m (T x) (w x)) := by
  refine continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h (z : Y × ℝ≥0) : (((m i).U (T z.1)):ℝ) ≠ 0 := by
    exact_mod_cast ((m i).Upos (hp _)).ne'
  simp only [pins,ContinuousMap.coe_mk]
  fun_prop (disch := exact h)

omit [Fintype ι] in
theorem η_cont {Y : Type*} [TopologicalSpace Y] {T : Y → ℝ≥0} {a y : Y → V}
    {w : Y → Ω₀} {s : Y → ℝ} (ht : Continuous T) (ha : Continuous a) (hy : Continuous y)
    (hw : Continuous w) (hs : Continuous s) (hp : ∀ x, 0 < T x) :
    Continuous (fun x => η m (T x) (a x) (y x) (w x) (s x)) := by
  refine continuous_pi fun i => ?_
  have h (x) : (((m i).var (T x)):ℝ) ≠ 0 := by exact_mod_cast ((m i).varPos (hp x)).ne'
  simp only [η,Mode.coeff]
  fun_prop (disch := exact h)

theorem pins_law (T : ℝ≥0) :
    MeasurePreserving (pins m T) (Noise.law ι) (residualMeasure m T) := by
  have hm : Measurable (pins m T) := by
    apply Continuous.measurable
    refine continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [pins,ContinuousMap.coe_mk]
    fun_prop
  refine ⟨hm,?_⟩
  rw [← Noise.raw_drivers.map_eq,Measure.map_map hm Noise.raw_drivers.measurable]
  exact (measurePreserving_pi (fun _ : ι => gaussianLimit) (fun i => (m i).noiseLaw T)
    (fun i => (show MeasurePreserving (HistoricalFieldAudit.residual ((m i).U T)) gaussianLimit ((m i).noiseLaw T)
      from ⟨residual_measurable _,rfl⟩))).map_eq

omit [Fintype ι] in
theorem rect (T : ℝ≥0) (a : V) (ω : Wiener.Sample ι) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) T) :
    η m T a (a + Noise.z m (fun i => raw (ω i)) T)
      (fun i => HistoricalFieldAudit.residual ((m i).U T) (ω i)) s = Noise.z m (fun i => raw (ω i)) s := by
  let v : ℝ≥0 := ⟨s,hs.1⟩
  have ht : v ≤ T := hs.2
  have he : s.toNNReal = v := NNReal.eq (Real.coe_toNNReal s hs.1)
  ext i
  simp only [η,he,min_eq_left ht,Pi.add_apply,add_sub_cancel_left,Noise.z_nn]
  change (m i).c v * _ + (m i).coeff T v * (m i).Z T (ω i) =
    Noise.z m (fun i => raw (ω i)) (↑v) i
  rw [Noise.z_nn]
  exact (m i).reconstruct T ht _

theorem pin_test (T : ℝ≥0) (ht : 0 < T) (a : V) {A : Set V} (ha : MeasurableSet A)
    (F : Z → ℝ≥0∞)
    (hF : Measurable (fun p : V × Ω₀ => F (η m T a p.1 p.2)))
    (hw : Measurable (fun w : Ω₀ => F (Noise.z m w)))
    (hg : ∀ z z', EqOn z z' (Icc (0:ℝ) T) → F z = F z') :
    (∫⁻ w, F (Noise.z m w) * A.indicator (fun _ => 1) (a + Noise.z m w T) ∂Noise.law ι) =
      ∫⁻ y in A, ENNReal.ofReal (density m T a y) *
        ∫⁻ w, F (η m T a y (pins m T w)) ∂Noise.law ι := by
  let φ (p : V × Ω₀) := F (η m T a p.1 p.2) * A.indicator (fun _ => 1) p.1
  have hφ : Measurable φ := hF.mul ((measurable_const.indicator ha).comp measurable_fst)
  let c (i : ι) := ContinuousMap.const ℝ≥0 (a i)
  have he := (modes_law m T c).lintegral_comp hφ
  have hx : Measurable (fun w : Ω₀ => F (Noise.z m w) *
      A.indicator (fun _ => (1:ℝ≥0∞)) (a + Noise.z m w T)) :=
    hw.mul ((measurable_const.indicator ha).comp (continuous_const.add
      (raw_cont m (s:=fun _ => (↑T:ℝ)) continuous_id continuous_const)).measurable)
  refine (Noise.raw_drivers.lintegral_comp hx).symm.trans (Eq.trans ?_ (he.trans ?_))
  · refine lintegral_congr_ae (Eventually.of_forall fun ω => ?_)
    have heq : (fun i => (m i).endpoint T (c i) (ω i)) =
        a + Noise.z m (fun i => raw (ω i)) T := by
      ext i
      rw [Pi.add_apply,Noise.z_nn];rfl
    simp only [φ,heq]
    exact congrArg (· * _) (hg _ _ (fun s hs => (rect m T a ω hs).symm))
  · have hd : Measurable (fun y => ENNReal.ofReal (density m T a y)) :=
      ((density_cont m T).comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    rw [lintegral_prod _ hφ.aemeasurable,density_law m T c ht, show (fun i => (c i) T) = a from rfl,
      lintegral_withDensity_eq_lintegral_mul _ hd hφ.lintegral_prod_right',
      ← lintegral_indicator ha]
    refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases h : y ∈ A
    · simp only [Pi.mul_apply,φ,indicator_of_mem h,mul_one]
      exact congrArg (ENNReal.ofReal (density m T a y) * ·) ((pins_law m T).lintegral_comp
        (show Measurable (fun w => F (η m T a y w)) from
          hF.comp (measurable_const.prodMk measurable_id))).symm
    · simp [φ,h]

end RenewableSelfRevision.Schedule
end

/-! ## Weights -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I]
    [DiscreteTopology I]  [TopologicalSpace X]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)

omit [TopologicalSpace I] [DiscreteTopology I] in
theorem mass_local (n : ℕ) (p : B) {T : ℝ} (ht : p.1 ≤ T) (hp : 0 ≤ p.1)
    (u : Run n) (z z' : Z) (hz : EqOn z z' (Icc 0 T)) :
    mass C G b m c n p T u z = mass C G b m c n p T u z' := by
  have he (q : B) (h : 0 ≤ q.1) (t : ℝ) (hv : t ≤ T) :
      hold C G b m c q z t = hold C G b m c q z' t := by
    unfold hold
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv'
    simp only [rate,hz (show v ∈ Icc 0 T from ⟨h.trans hv'.1.le,hv'.2.trans hv⟩)]
  induction n generalizing p with
  | zero => exact he p hp T le_rfl
  | succ n ih =>
    let t := cross p.1 T (u 0)
    have h := between ht (u 0)
    have hd := ih (next C b m c p t) h.2 (hp.trans h.1) (tail u)
    have hv : rate C G b m c p z t = rate C G b m c p z' t := by
      unfold rate; rw [hz (show t ∈ Icc 0 T from ⟨hp.trans h.1,h.2⟩)]
    simp only [mass,he p hp _ h.2,hd,hv,t]

theorem last_cont (n : ℕ) {Y : Type*} [TopologicalSpace Y] {p : Y → ℝ × State I X ι}
    {t : Y → ℝ} {u : Y → Run n} (hp : Continuous p) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun x => last C b m c n (p x) (t x) (u x)) := by
  induction n generalizing p with
  | zero => exact mean_cont m c hp ht
  | succ n ih =>
    have hv : Continuous (fun x => cross (p x).1 (t x) (u x 0)) := by unfold cross; fun_prop
    have hr : Continuous (fun x => tail (u x)) := by unfold tail; fun_prop
    exact ih (next_cont C b m c hp hv) hr

def pinned (n : ℕ) (x : E) (T : ℝ≥0) (u : Run n) (w : Ω₀) (y : V) :=
  mass C G b m c n (0,x) T u
    (η m T (last C b m c n (0,x) T u) y (pins m T w))

theorem pinned_cont (n : ℕ) (x : E) {Y : Type*} [TopologicalSpace Y]
    {T : Y → ℝ≥0} {u : Y → Run n} {w : Y → Ω₀} {y : Y → V}
    (ht : Continuous T) (hu : Continuous u) (hw : Continuous w)
    (hy : Continuous y) (hp : ∀ a, 0 < T a) :
    Continuous (fun a => pinned C G b m c n x (T a) (u a) (w a) (y a)) := by
  have hs : Continuous (fun a => (T a : ℝ)) := by fun_prop
  have hl := last_cont C b m c (p:=fun _ => (0,x)) n continuous_const hs hu
  let z (a : Y) := η m (T a) (last C b m c n (0,x) (T a) (u a)) (y a) (pins m (T a) (w a))
  have hz : Continuous (Function.uncurry z) :=
    η_cont m (ht.comp continuous_fst) (hl.comp continuous_fst) (hy.comp continuous_fst)
      ((pins_cont m ht hw hp).comp continuous_fst) continuous_snd (fun a => hp a.1)
  exact (curves C G b m c (p:=fun _ => (0,x)) n continuous_const hs hu hz).2

variable [Fintype ι]
def integrand (n : ℕ) (x : E) (T : ℝ≥0) (u : Run n) (w : Ω₀) (y : V) :=
  density m T (last C b m c n (0,x) T u) y * pinned C G b m c n x T u w y

omit [TopologicalSpace I] [DiscreteTopology I] in
theorem integrand_nn (n : ℕ) (x : E) {T : ℝ≥0} (ht : 0 < T) (u : Run n) (w : Ω₀) (y : V) :
    0 ≤ integrand C G b m c n x T u w y :=
  mul_nonneg (density_pos m T ht _ _).le (mass_nonneg C G b m c n (0,x) T.coe_nonneg _ _)

theorem integrand_cont (n : ℕ) (x : E) {T : ℝ≥0} (ht : 0 < T) :
    Continuous (fun p : (Run n × Ω₀) × V =>
      integrand C G b m c n x T p.1.1 p.1.2 p.2) :=
  ((density_cont m T).comp ((last_cont C b m c (p:=fun _ => (0,x)) (t:=fun _ => (↑T:ℝ))
    n continuous_const continuous_const (continuous_fst.comp continuous_fst)).prodMk
    continuous_snd)).mul (pinned_cont C G b m c n x continuous_const
      (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_snd (fun _ => ht))

end RenewableSelfRevision.Schedule
end

/-! ## Density -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)

def base (ι : Type*) [Fintype ι] (n : ℕ) := (cube n).prod (Noise.law ι)
instance finite_base (n : ℕ) : IsProbabilityMeasure (base ι n) := by unfold base; infer_instance

def sub (n : ℕ) (x : E) (T : ℝ≥0) (y : V) :=
   ∫⁻ p, ENNReal.ofReal (integrand C G b m c n x T p.1 p.2 y) ∂base ι n

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] in
theorem pin_payoff (n : ℕ) (x : E) {T : ℝ≥0} (ht : 0 < T) (u : Run n)
    {A : Set V} (ha : MeasurableSet A) :
    (∫⁻ w, payoff C G b m c n (0,x) T A w u ∂Noise.law ι) =
      ∫⁻ y in A, ∫⁻ w, ENNReal.ofReal (integrand C G b m c n x T u w y) ∂Noise.law ι := by
  let a := last C b m c n (0,x) T u
  let F (z : Z) := ENNReal.ofReal (mass C G b m c n (0,x) T u z)
  have he : Measurable (fun p : V × Ω₀ => F (η m T a p.1 p.2)) := by
    have hz : Continuous (Function.uncurry (fun p : V × Ω₀ => η m T a p.1 p.2)) :=
      η_cont m (a:=fun _ => a) continuous_const continuous_const
        (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
          continuous_snd (fun _ => ht)
    exact (curves C G b m c (p:=fun _ => (0,x)) (u:=fun _ => u) (t:=fun _ => (↑T:ℝ))
      n continuous_const continuous_const continuous_const hz).2.measurable.ennreal_ofReal
  have hw : Measurable (fun w : Ω₀ => F (Noise.z m w)) :=
    (curves C G b m c (p:=fun _ => (0,x)) (u:=fun _ => u) (t:=fun _ => (↑T:ℝ))
      (z:=fun w => Noise.z m w) n continuous_const continuous_const continuous_const
        (Noise.z_cont m)).2.measurable.ennreal_ofReal
  refine (pin_test m T ht a ha F he hw (fun z z' e => congrArg ENNReal.ofReal
    (mass_local C G b m c n (0,x) T.coe_nonneg le_rfl u z z' e))).trans ?_
  refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  simp only [integrand,ENNReal.ofReal_mul (density_pos m T ht _ _).le]
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

omit [MeasurableSpace I] [BorelSpace I] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] in
theorem meas (n : ℕ) (x : E) {T : ℝ≥0} (ht : 0 < T) :
    Measurable (sub C G b m c n x T) :=
  (integrand_cont C G b m c n x ht).measurable.ennreal_ofReal.lintegral_prod_left'

theorem swap3 {n : ℕ} (f : (Run n × Ω₀) × V → ℝ≥0∞)
    (hf : Measurable f) (A : Set V) :
    (∫⁻ y in A, ∫⁻ p, f (p,y) ∂base ι n) =
      ∫⁻ u, (∫⁻ y in A, ∫⁻ w, f ((u,w),y) ∂Noise.law ι) ∂cube n := by
  have hh : Measurable (fun r : (V × Run n) × Ω₀ => f ((r.1.2,r.2),r.1.1)) :=
    hf.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_fst.comp measurable_fst))
  have hv : Measurable (fun p : V × Run n => ∫⁻ w, f ((p.2,w),p.1) ∂Noise.law ι) :=
    hh.lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ:=volume.restrict A) (ν:=cube n)
    (f:=fun y u => ∫⁻ w, f ((u,w),y) ∂Noise.law ι) hv.aemeasurable)
  refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
  exact lintegral_prod (fun p => f (p,y))
    (hf.comp (measurable_id.prodMk (measurable_const (a:=y)))).aemeasurable

theorem physical (n : ℕ) (x : E) {T : ℝ≥0} (ht : 0 < T)
    {j : I} {d : I → Option ℕ} (h : Chain C j d) (hx : d x.1 = some n) :
    volume.withDensity (sub C G b m c n x T) = Reaction.law C G b m c x j T := by
  ext A ha
  have hf := (integrand_cont C G b m c n x ht).measurable.ennreal_ofReal
  rw [withDensity_apply _ ha,average C G b m c h ha x n hx T.coe_nonneg]
  refine (swap3 _ hf A).trans ?_
  exact lintegral_congr_ae (Eventually.of_forall fun u => (pin_payoff C G b m c n x ht u ha).symm)

theorem identification (n : ℕ) (x : E) {T : ℝ≥0} (ht : 0 < T)
    {j : I} {d : I → Option ℕ} (h : Chain C j d) (hx : d x.1 = some n) :
    Reaction.q C G b m c x j T =ᵐ[volume] sub C G b m c n x T := by
  unfold Reaction.q
  rw [← physical C G b m c n x ht h hx]
  exact Measure.rnDeriv_withDensity _ (meas C G b m c n x ht)

end RenewableSelfRevision.Schedule
end

/-! ## Modal -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] (m : ι → Mode)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
variable {X : Type*} [TopologicalSpace X] [DecidableEq ι]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (w : X → Profile K) (hw : Continuous w) (φ : ι → Profile K)
local notation "G₀" => modal μ hk w hw φ
variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]

theorem field (i : ι) {x : Y → X} {r p : Y → V}
    (hx : Continuous x) (hr : Continuous r) (hp : Continuous p)
    (hu : ∀ t j, |p t j| ≤ 1) :
    Smooth Bdd i (fun q : Y × V =>
      (G₀).read (x q.1,fun j => r q.1 j + p q.1 j * q.2 j)) := by
  let a (q : K × Y) := w (x q.2) q.1 + ∑ j, r q.2 j * φ j q.1
  let b (q : K × Y) (j : ι) := p q.2 j * φ j q.1
  have ha : Continuous a := by
    unfold a
    exact (Continuous.eval (hw.comp (hx.comp continuous_snd)) continuous_fst).add
      (by fun_prop)
  have hb : Continuous b := by unfold b; fun_prop
  have hB (q : K × Y) (j : ι) : |b q j| ≤ ∑ j, ‖φ j‖ := by
    rw [show b q j = _ from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu _ j)).trans
      (((φ j).norm_coe_le_norm q.1).trans
        (Finset.single_le_sum (f:=fun j => ‖φ j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)))
  have hev : (fun q : Y × V =>
      (G₀).read (x q.1,fun j => r q.1 j + p q.1 j * q.2 j)) =
      avg μ (fun z => HistoricalDynamics.Fields.ligand k (HistoricalFieldRegular.signal a b z)) := by
    funext q
    unfold avg modal occupied HistoricalFieldRegular.signal
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul,a,b,add_mul,Finset.sum_add_distrib,add_assoc]
    simp only [mul_assoc,mul_comm,mul_left_comm]
  rw [hev]
  exact average_bdd μ (profile hk ha hb hB i)

theorem at_time (i : ι) {x : Y → X} {r a : Y → V} {T : Y → ℝ≥0}
    {v : Y → Ω₀} {s : Y → ℝ}
    (hx : Continuous x) (hr : Continuous r) (ha : Continuous a)
    (ht : Continuous T) (hv : Continuous v) (hs : Continuous s) (hT : ∀ u, 0 < T u) :
    Smooth Bdd i (fun q : Y × V =>
      (G₀).read (x q.1,r q.1 + η m (T q.1) (a q.1) q.2 (v q.1) (s q.1))) := by
  let b (y : Y) := r y + η m (T y) (a y) 0 (v y) (s y)
  let p (u : Y) (j : ι) := (m j).coeff (T u) (min (s u).toNNReal (T u))
  have hb : Continuous b := hr.add (η_cont m ht ha continuous_const hv hs hT)
  have hp : Continuous p := by
    refine continuous_pi fun j => ?_
    have h (u) : (((m j).var (T u)):ℝ) ≠ 0 := by exact_mod_cast ((m j).varPos (hT u)).ne'
    unfold p Mode.coeff
    fun_prop (disch := exact h)
  have hu (u j) : |p u j| ≤ 1 := by
    have h := (m j).coeff_bounds (T u) (min_le_right (s u).toNNReal (T u))
    exact (abs_of_nonneg h.1).le.trans h.2
  have he (q : Y × V) :
      r q.1 + η m (T q.1) (a q.1) q.2 (v q.1) (s q.1) =
        (fun j => b q.1 j + p q.1 j * q.2 j) := by
    ext j
    simp [b,p,η]
    ring
  simp_rw [he]
  exact field μ hk w hw φ i hx hb hp hu

end RenewableSelfRevision.Schedule
end

/-! ## Payment -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I]
    [DiscreteTopology I] [Fintype I] [Fintype ι] [DecidableEq ι]  [TopologicalSpace X]

variable (C : Channels I) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (w : X → Profile K) (hw : Continuous w) (φ : ι → Profile K)
local notation "G₀" => modal μ hk w hw φ
variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
variable {p : Y → ℝ × State I X ι} {t : Y → ℝ} {a : Y → ι → ℝ}
    {T : Y → ℝ≥0} {v : Y → ι → Path}

omit [Fintype ι] [FirstCountableTopology Y] in
theorem finite_value (i : ι) (f : I → ℝ) (hp : Continuous p) :
    Smooth Bdd i (fun q : Y × V => f (p q.1).2.1) :=
  Smooth.fixed ((show Continuous f from continuous_of_discreteTopology).comp hp.snd.fst)
    (M:=∑ j, |f j|) (fun _ => Finset.single_le_sum (f:=fun j => |f j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _))

theorem rate_smooth (i : ι) (hp : Continuous p) (hs : Continuous t)
    (ha : Continuous a) (ht : Continuous T) (hv : Continuous v) (hT : ∀ u, 0 < T u) :
    Smooth Bdd i (fun q : Y × V =>
      rate C G₀ b m c (p q.1) (η m (T q.1) (a q.1) q.2 (v q.1)) (t q.1)) := by
  have he : Continuous (fun u => env b (p u) (t u)) :=
    b.joint.comp ((hs.sub hp.fst).prodMk hp.snd.snd.fst)
  have hx := at_time m μ hk w hw φ i he (mean_cont m c hp hs) ha ht hv hs hT
  have hh := (finite_value i C.k hp).mul hx
  simp only [Pi.mul_def] at hh
  exact hh

theorem hold_smooth (i : ι) (hp : Continuous p) (hs : Continuous t)
    (ha : Continuous a) (ht : Continuous T) (hv : Continuous v) (hT : ∀ u, 0 < T u)
    {d : ℝ} (h : ∀ u, (p u).1 ≤ t u) (hu : ∀ u, t u - (p u).1 ≤ d) :
    Smooth Bdd i (fun q : Y × V =>
      hold C G₀ b m c (p q.1) (η m (T q.1) (a q.1) q.2 (v q.1)) (t q.1)) := by
  let σ (z : ℝ × Y) := cross (p z.2).1 (t z.2) z.1
  have hσ : Continuous σ := by unfold σ cross; fun_prop
  have hr := rate_smooth C b m c μ hk w hw φ i (hp.comp continuous_snd) hσ
    (ha.comp continuous_snd) (ht.comp continuous_snd) (hv.comp continuous_snd)
    (fun z => hT z.2)
  have he := average_bdd τ (hr.add (finite_value i C.ω (hp.comp continuous_snd)))
  have hd : Smooth Bdd i (fun q : Y × V => -(t q.1 - (p q.1).1)) := by
    refine Smooth.fixed (hs.sub hp.fst).neg (M:=d) (fun u => ?_)
    rw [abs_neg,abs_of_nonneg (sub_nonneg.mpr (h u))]
    exact hu u
  have hw' := (hd.mul he).exponential
  apply Eq.mp _ hw'
  congr 1
  funext q
  simp only [hold,affine_real (h q.1),Pi.mul_apply,Pi.add_apply,avg,σ,Function.comp_apply,neg_mul]

theorem mass_smooth (i : ι) (n : ℕ) {u : Y → Run n} (hp : Continuous p)
    (ha : Continuous a) (ht : Continuous T) (hv : Continuous v) (hT : ∀ u, 0 < T u)
    (h : ∀ r, 0 ≤ (p r).1) (hu : ∀ r, (p r).1 ≤ (T r:ℝ)) {d : ℝ} (hd : ∀ r, (T r:ℝ) ≤ d)
    (hc : Continuous u) :
    Smooth Bdd i (fun q : Y × V =>
      mass C G₀ b m c n (p q.1) (T q.1) (u q.1) (η m (T q.1) (a q.1) q.2 (v q.1))) := by
  have hs : Continuous (fun r => (T r:ℝ)) := by fun_prop
  induction n generalizing p with
  | zero =>
    simp only [mass]
    have he := hold_smooth C b m c μ hk w hw φ i hp hs ha ht hv hT hu (d:=d)
      (fun r => (sub_le_self _ (h r)).trans (hd r))
    exact he
  | succ n ih =>
    let s (r : Y) := cross (p r).1 (T r) (u r 0)
    have hσ : Continuous s := by unfold s cross; fun_prop
    have hh (r) : s r ∈ Icc (p r).1 (T r:ℝ) := between (hu r) _
    have hi := ih (next_cont C b m c hp hσ) (fun r => (h r).trans (hh r).1)
      (fun r => (hh r).2) (u:=fun r => tail (u r)) (by unfold tail; fun_prop)
    have hr := rate_smooth C b m c μ hk w hw φ i hp hσ ha ht hv hT
    have hw' := hold_smooth C b m c μ hk w hw φ i hp hσ ha ht hv hT (fun r => (hh r).1)
      (d:=d) (fun r => (sub_le_self _ (h r)).trans ((hh r).2.trans (hd r)))
    have hj : Smooth Bdd i (fun q : Y × V => (T q.1:ℝ) - (p q.1).1) := by
      refine Smooth.fixed (hs.sub hp.fst) (M:=d) (fun r => ?_)
      rw [abs_of_nonneg (sub_nonneg.mpr (hu r))]
      exact (sub_le_self _ (h r)).trans (hd r)
    have hg := (hj.mul (hw'.mul hr)).mul hi
    simp only [Pi.mul_def] at hg
    simp only [mass]
    exact hg

end RenewableSelfRevision.Schedule
end

/-! ## Clamp -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace X]
variable (C : Channels I) (b : Background X) (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "B" => (ℝ × State I X ι)

omit [TopologicalSpace X] in
theorem mean_bound (p : B) {t : ℝ} (ht : p.1 ≤ t) (j : ι) {U : ℝ}
    (hy : |p.2.2.2 j| ≤ U) (hc : |c p.2.1 j / (m j).a| ≤ U) :
    |mean m c p t j| ≤ U := by
  let d := Noise.attenuation (m j) (t-p.1)
  have hlo : 0 ≤ d := (exp_pos _).le
  have hhi : 0 ≤ 1-d := sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (m j).ha.le) (sub_nonneg.mpr ht)))
  have he : mean m c p t j = d * p.2.2.2 j - (1-d)*(c p.2.1 j / (m j).a) := by
    unfold mean d; ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hlo,abs_of_nonneg hhi]
  exact (add_le_add (mul_le_mul_of_nonneg_left hy hlo)
    (mul_le_mul_of_nonneg_left hc hhi)).trans_eq (by ring)

theorem last_bound (n : ℕ) (p : B) {t : ℝ} (ht : p.1 ≤ t) (u : Run n) (j : ι) {U : ℝ}
    (hy : |p.2.2.2 j| ≤ U) (hc : ∀ i, |c i j / (m j).a| ≤ U) :
    |last C b m c n p t u j| ≤ U := by
  induction n generalizing p with
  | zero => exact mean_bound m c p ht j hy (hc _)
  | succ n ih =>
    have h := between ht (u 0)
    exact ih (next C b m c p _) h.2 (tail u) (mean_bound m c p h.1 j hy (hc _))

variable [Fintype I] [Fintype ι]
theorem end_bound (n : ℕ) (x : E) :
    ∃ U, ∀ T : ℝ≥0, ∀ u : Run n, ∀ j, |last C b m c n (0,x) T u j| ≤ U := by
  obtain ⟨U,hU⟩ := (finite_range (fun j => |x.2.2 j|)).bddAbove
  obtain ⟨D,hD⟩ := (finite_range (fun q : I × ι => |c q.1 q.2 / (m q.2).a|)).bddAbove
  exact ⟨max U D,fun T u j => last_bound C b m c n (0,x) T.coe_nonneg u j
    ((hU (mem_range_self j)).trans (le_max_left ..))
    (fun i => (hD (mem_range_self (i,j))).trans (le_max_right ..))⟩

def window (a d t : ℝ) := (max a (min d t)).toNNReal
@[fun_prop] theorem window_cont (a d : ℝ) : Continuous (window a d) := by unfold window; fun_prop

theorem window_lim {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (t : ℝ) :
    (window a d t : ℝ) ∈ Icc a d := by
  rw [window, Real.coe_toNNReal _ (ha.le.trans (le_max_left ..))]
  exact ⟨le_max_left ..,max_le had (min_le_left ..)⟩

theorem window_pos {a : ℝ} (ha : 0 < a) (d t : ℝ) : 0 < window a d t :=
  Real.toNNReal_pos.mpr (ha.trans_le (le_max_left ..))

theorem window_eq {a d s : ℝ} (ha : 0 < a) (h : s ∈ Icc a d) : (window a d s : ℝ) = s := by
  rw [window,min_eq_right h.2,max_eq_right h.1,Real.coe_toNNReal s (ha.le.trans h.1)]

theorem variance_bound {a d : ℝ} (ha : 0 < a) (had : a ≤ d) :
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧
      ∀ t j, ((m j).var (window a d t) : ℝ) ∈ Icc l U := by
  have hh (j : ι) : 0 < ((m j).var a.toNNReal : ℝ) := by
    exact_mod_cast (m j).varPos (Real.toNNReal_pos.mpr ha)
  obtain ⟨l,he⟩ := (finite_range (fun j => ((m j).var a.toNNReal : ℝ)⁻¹)).bddAbove
  have hl := zero_lt_one.trans_le (le_max_left 1 l)
  have he' (j : ι) : (max 1 l)⁻¹ ≤ ((m j).var a.toNNReal : ℝ) := by
    exact (inv_le_comm₀ hl (hh j)).mpr ((he (mem_range_self j)).trans (le_max_right ..))
  obtain ⟨U,hU⟩ := (finite_range (fun j => ((m j).var d.toNNReal : ℝ))).bddAbove
  refine ⟨(max 1 l)⁻¹,max 1 U,inv_pos.mpr hl,zero_lt_one.trans_le (le_max_left ..),fun t j => ?_⟩
  have lo : a.toNNReal ≤ window a d t := Real.toNNReal_le_toNNReal (le_max_left ..)
  have hi : window a d t ≤ d.toNNReal := Real.toNNReal_le_toNNReal (max_le had (min_le_left ..))
  exact ⟨(he' j).trans (NNReal.coe_le_coe.mpr ((m j).varMono lo)),
    (NNReal.coe_le_coe.mpr ((m j).varMono hi)).trans
      ((hU (mem_range_self j)).trans (le_max_right ..))⟩

end RenewableSelfRevision.Schedule
end

/-! ## Version -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I]
    [DiscreteTopology I] [Fintype I] [Fintype ι] [DecidableEq ι]  [TopologicalSpace X]

variable (C : Channels I) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (w : X → Profile K) (hw : Continuous w) (φ : ι → Profile K)
local notation "G₀" => modal μ hk w hw φ
variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
variable {p : Y → ℝ × State I X ι} {t : Y → ℝ} {a : Y → ι → ℝ}
    {T : Y → ℝ≥0} {v : Y → ι → Path}

abbrev Args (ι : Type*) (n : ℕ) := (Run n × (ι → Path)) × ℝ

def rep (G : Gate (X × V)) (n : ℕ) (x : E) (a d : ℝ) : Form ℝ ι :=
   avg (base ι n) (fun z =>
     integrand C G b m c n x (window a d z.1.2) z.1.1.1 z.1.1.2 z.2)

variable {a₀ d₀ : ℝ} (ha : 0 < a₀) (had : a₀ ≤ d₀)

include ha had in
theorem smooth_rep (i : ι) (n : ℕ) (x : E) :
    Smooth Fast i (rep C b m c G₀ n x a₀ d₀) := by
  let T (z : Args ι n) := window a₀ d₀ z.2
  let r (z : Args ι n) := last C b m c n (0,x) (T z) z.1.1
  let u (z : Args ι n) := z.1.1
  let v (z : Args ι n) := pins m (T z) z.1.2
  have ht : Continuous T := (window_cont _ _).comp continuous_snd
  have hu : Continuous u := continuous_fst.comp continuous_fst
  have hp (z) : 0 < T z := window_pos ha _ _
  have hs : Continuous (fun z => (T z:ℝ)) := by fun_prop
  have hv : Continuous v := pins_cont m ht (continuous_snd.comp continuous_fst) hp
  have hr : Continuous r := last_cont C b m c (p:=fun _ => (0,x)) n continuous_const hs hu
  have hW := mass_smooth C b m c μ hk w hw φ i n (p:=fun _ => (0,x)) continuous_const
    hr ht hv hp (fun _ => le_rfl) (fun z => (T z).coe_nonneg) (d:=d₀)
    (fun z => (window_lim ha had z.2).2) hu
  obtain ⟨U,hU⟩ := end_bound C b m c n x
  obtain ⟨l,D,hl,hD,hlim⟩ := variance_bound m ha had
  have hg : Continuous (fun z j => ((m j).var (T z) : ℝ)) := by fun_prop
  have he := bridge_density (base ι n) hW hr hg (M:=U) (fun z j => hU (T z) (u z) j)
    hl hD (fun z j => hlim z.2 j)
  exact he

omit [DecidableEq ι] in
include ha in
theorem version [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace I] [BorelSpace I] (G : Gate (X × V)) (n : ℕ) (x : E)
    {j : I} {d : I → Option ℕ} (h : Chain C j d) (hx : d x.1 = some n)
    {s : ℝ} (hs : s ∈ Icc a₀ d₀) :
    ∀ᵐ y, rep C b m c G n x a₀ d₀ (s,y) = (Reaction.q C G b m c x j s y).toReal := by
  have ht := window_pos ha d₀ s
  have he := identification C G b m c n x ht h hx
  have hm := integrand_cont C G b m c n x ht
  have hq : Reaction.q C G b m c x j s =ᵐ[volume] sub C G b m c n x (window a₀ d₀ s) := by
    refine EventuallyEq.trans ?_ he
    rw [window_eq ha hs]
  filter_upwards [hq] with y hy
  rw [hy,rep,avg,sub]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p =>
    integrand_nn C G b m c n x ht p.1 p.2 y)
    (hm.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable

end RenewableSelfRevision.Schedule
end

/-! ## Apply -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
structure Board {I : Type*} (C : Channels I) where
  n : ℕ
  rank : I → ℕ
  unique : ∀ i j, rank j < n → rank i = rank j → i = j
  next : ∀ i, rank (C.go i) = min n (rank i + 1)
  lost : ∀ i, rank (C.loss i) = n

namespace Board
variable {I : Type*} {C : Channels I} (A : Board C)
def dist (j i : I) := if A.rank i ≤ A.rank j then some (A.rank j - A.rank i) else none

theorem chain {j : I} (hj : A.rank j < A.n) : Chain C j (A.dist j) := by
  constructor
  · intro i
    constructor
    · intro he
      apply A.unique _ _ hj
      unfold dist at he
      split at he <;> simp_all
      omega
    · rintro rfl; simp [dist]
  · intro i n
    simp only [dist,A.next]
    split <;> split <;> simp <;> omega
  · intro i
    exact .inl (by simp [dist,A.lost,not_le.mpr hj])

theorem before {j i : I} (hj : A.rank j < A.n)
    (h : i = j ∨ C.go i = j ∨ C.loss i = j) : A.rank i < A.n := by
  rcases h with rfl|rfl|rfl
  · exact hj
  · rw [A.next] at hj;omega
  · rw [A.lost] at hj;omega

end Board
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (w : X → Profile K) (hw : Continuous w) (φ : ι → Profile K)
local notation "G₀" => modal μ hk w hw φ
variable [DecidableEq ι] [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    (A : Board C) (x : State I X ι)

def classes (a d s : ℝ) (i : I) (y : V) :=
  if A.rank i < A.n then rep C b m c G₀ (A.rank i) x a d (s,y)
  else (Reaction.q C G₀ b m c x i s y).toReal

local notation "F" => classes C b m c μ hk w hw φ A x

omit [DecidableEq ι] [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem classes_eq (hx : A.rank x.1 = 0) {a d s : ℝ} (ha : 0 < a) (hs : s ∈ Icc a d)
    (i : I) :
    ∀ᵐ y, (F) a d s i y = (Reaction.q C G₀ b m c x i s y).toReal := by
  by_cases hi : A.rank i < A.n
  · simp only [classes,if_pos hi]
    have he : A.dist i x.1 = some (A.rank i) := by simp [Board.dist,hx]
    exact version C b m c ha G₀ _ x (A.chain hi) he hs
  · simp [classes,hi]

omit [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem classes_smooth {a d : ℝ} (ha : 0 < a) (had : a ≤ d) {i : I} (hi : A.rank i < A.n)
    (j : ι) :
    Smooth Fast j (fun z : ℝ × V => (F) a d z.1 i z.2) := by
  simp only [classes,if_pos hi]
  exact smooth_rep C b m c μ hk w hw φ ha had j (A.rank i) x

theorem local_pde (hx : A.rank x.1 = 0) {a d : ℝ} (ha : 0 < a) (had : a ≤ d)
    {j : I} (hj : A.rank j < A.n) :
    ∃ R, PDE.Regular (fun s => (F) a d s j) R ∧
      (∀ s, ∃ D U DD, PDE.Jet m (c j) ((F) a d s j)
        (Reaction.exchange C G₀ b x (t:=s) ((F) a d s) j) D U DD ∧
          R s = PDE.op m D DD (Reaction.exchange C G₀ b x (t:=s) ((F) a d s) j)) ∧
      ∀ u ∈ Ioo a d, ∀ y, HasDerivAt (fun s => (F) a d s j y) (R u y) u := by
  have he (s) (hs : s ∈ Icc a d) (i) := classes_eq C b m c μ hk w hw φ A x hx ha hs i
  have hi (s) (hs : s ∈ Icc a d) (i) : Integrable ((F) a d s i) := by
    refine Integrable.congr ?_ (EventuallyEq.symm (he s hs i))
    exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have hh (i) (h : i = j ∨ C.go i = j ∨ C.loss i = j) :=
    (classes_smooth C b m c μ hk w hw φ A x ha had (A.before hj h)
      (Classical.arbitrary ι)).1
  exact precursor C G₀ b m c x j ((F) a d) ha he hi hh
    (classes_smooth C b m c μ hk w hw φ A x ha had hj)

end RenewableSelfRevision.Schedule
end

/-! ## Time -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)
local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "V" => (ι → ℝ)
local notation "Ω₀" => (ι → Path)
local notation "Z" => (ℝ → ι → ℝ)
local notation "B" => (ℝ × State I X ι)
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (w : X → Profile K) (hw : Continuous w) (φ : ι → Profile K)
local notation "G₀" => modal μ hk w hw φ
variable [DecidableEq ι] [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    (A : Board C) (x : State I X ι)

local notation "F" => classes C b m c μ hk w hw φ A x

def densityAt (s : ℝ) := (F) s s s

local notation "Q" => densityAt C b m c μ hk w hw φ A x

omit [DecidableEq ι] [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem agree_window {a d s : ℝ} (hs : s ∈ Icc a d) :
    (Q) s = (F) a d s := by
  funext i y
  unfold densityAt classes rep avg
  simp only [window,min_self,max_self,min_eq_right hs.2,max_eq_right hs.1]

omit [DecidableEq ι] [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem represented (hx : A.rank x.1 = 0) {s : ℝ} (hs : 0 < s) (i : I) :
    ∀ᵐ y, (Q) s i y = (Reaction.q C G₀ b m c x i s y).toReal :=
  classes_eq C b m c μ hk w hw φ A x hx hs (show s ∈ Icc s s from ⟨le_rfl,le_rfl⟩) i

theorem pointwise (hx : A.rank x.1 = 0) {j : I} (hj : A.rank j < A.n)
    {t : ℝ} (ht : 0 < t) :
    ∃ D U DD, PDE.Jet m (c j) ((Q) t j)
      (Reaction.exchange C G₀ b x (t:=t) ((Q) t) j) D U DD ∧
        ∀ y, HasDerivAt (fun s => (Q) s j y)
          (PDE.op m D DD (Reaction.exchange C G₀ b x (t:=t) ((Q) t) j) y) t := by
  have hi : t ∈ Ioo (t/2) (t+1) := ⟨by linarith, by linarith⟩
  have ha : 0 < t/2 := by positivity
  obtain ⟨R,_,he,hv⟩ := local_pde C b m c μ hk w hw φ A x hx ha
    (d:=t+1) (by linarith) hj
  obtain ⟨D,U,DD,hJ,hR⟩ := he t
  have ht' := agree_window C b m c μ hk w hw φ A x (Ioo_subset_Icc_self hi)
  rw [ht']
  refine ⟨D,U,DD,hJ,fun y => ?_⟩
  rw [← hR]
  refine HasDerivAt.congr_of_eventuallyEq (hv t hi y) ?_
  filter_upwards [Ioo_mem_nhds hi.1 hi.2] with s hs
  rw [agree_window C b m c μ hk w hw φ A x (Ioo_subset_Icc_self hs)]

end RenewableSelfRevision.Schedule
end

/-! ## Machine -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000

abbrev Phase (N : ℕ) := Fin N ⊕ Fin 6 ⊕ Unit
namespace Machine
variable {N : ℕ}

instance : BorelSpace (Phase N) := by
  constructor
  rw [borel_eq_top_of_discrete]
  refine top_unique fun s _ => measurableSet_sum_iff.mpr ⟨?_,measurableSet_sum_iff.mpr ⟨?_,?_⟩⟩
  all_goals exact (Set.to_countable _).measurableSet

def P (i : Fin N) : Phase N := .inl i
def mature (i : Fin 6) : Phase N := .inr (.inl i)
def dispersed : Phase N := .inr (.inr ())

def index : Phase N → ℕ
  | .inl i => i.val
  | .inr _ => N

def goes : Phase N → Phase N
  | .inl i => if h : i.val + 1 < N then P ⟨i.val+1,h⟩ else mature 0
  | .inr (.inl i) => mature (i+1)
  | .inr (.inr _) => dispersed

structure Rates (N : ℕ) where
  k : Fin N → ℝ
  r : ℝ
  ω : ℝ
  hk : ∀ i, 0 < k i
  hr : 0 < r
  hw : 0 < ω

variable (R : Rates N)

def device : Channels (Phase N) where
  go := goes
  loss _ := dispersed
  k := Sum.elim R.k (Sum.elim (fun _ => R.r) (fun _ => 0))
  ω := Sum.elim (fun _ => R.ω) (fun _ => 0)
  hk := by
    rintro (i|i|i)
    · exact (R.hk i).le
    · exact R.hr.le
    · exact le_rfl
  hw := by
    rintro (i|i)
    · exact R.hw.le
    · exact le_rfl

def board : Board (device R) where
  n := N
  rank := index
  unique := by
    rintro (i|i) (j|j) hj he
    · exact congrArg Sum.inl (Fin.ext he)
    · exact (lt_irrefl N hj).elim
    · exact (lt_irrefl N (he.trans_lt hj)).elim
    · exact (lt_irrefl N hj).elim
  next := by
    rintro (i|i|i)
    · change index (goes (Sum.inl i)) = min N (i.val+1)
      simp only [goes]
      split
      · exact (min_eq_right (by omega : i.val+1 ≤ N)).symm
      · exact (min_eq_left (by omega : N ≤ i.val+1)).symm
    · exact (min_eq_left (Nat.le_succ N)).symm
    · exact (min_eq_left (Nat.le_succ N)).symm
  lost _ := rfl

theorem reached (i : Fin N) : (board R).rank (P i) < (board R).n := i.isLt

variable [NeZero N]
theorem start : (board R).rank (P 0) = 0 := rfl

end Machine
end RenewableSelfRevision.Schedule
end

/-! ## Source -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
namespace Machine
variable {N : ℕ} (R : Rates N)
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : Phase N → ι → ℝ)
local notation "E" => State (Phase N) X ι
local notation "V" => (ι → ℝ)

open Reaction

def inflow (v : ℝ) (Q : Phase N → ℝ) (i : Fin N) :=
  if h : 0 < i.val then
    let j : Fin N := ⟨i.val-1,by omega⟩
    Q (P j) * (R.k j * v)
  else 0

def reaction (x : E) (t : ℝ) (Q : Phase N → PDE.Data ι) (i : Fin N) (y : V) :=
  let v := G.read (b.step t x.2.1,y)
  inflow R v (fun j => Q j y) i - Q (P i) y * (R.k i * v + R.ω)

theorem one {j k : Phase N} (h : k = j) : flag {j} k = 1 := by simp [flag,h]
theorem none {j k : Phase N} (h : k ≠ j) : flag {j} k = 0 := by simp [flag,h]

theorem prev (i : Fin N) (j : Phase N) (h : (device R).go j = P i) :
    ∃ k : Fin N, j = P k ∧ k.val + 1 = i.val := by
  change goes j = _ at h
  rcases j with j|j|j
  · simp only [goes,P,mature] at h
    split at h
    · exact ⟨j,rfl,congrArg Fin.val (Sum.inl.inj h)⟩
    · contradiction
  · contradiction
  · contradiction

theorem incoming (v : ℝ) (Q : Phase N → ℝ) (i : Fin N) :
    (∑ j, Q j * ((device R).k j * v) * flag {P i} ((device R).go j)) =
      inflow R v Q i := by
  unfold inflow
  split
  next h =>
    let k : Fin N := ⟨i.val-1,by omega⟩
    have hk : (device R).go (P k) = P i := by
      have hh : k.val+1 = i.val := by simp [k];omega
      change goes (.inl k) = P i
      rw [goes,dif_pos (hh.trans_lt i.isLt)]
      exact congrArg P (Fin.ext hh)
    rw [Finset.sum_eq_single (P k),one hk,mul_one]
    · rfl
    · intro j _ hj
      have hn : (device R).go j ≠ P i := by
        intro he
        obtain ⟨l,hl,hr⟩ := prev R i j he
        apply hj
        exact hl.trans (congrArg P (Fin.ext (by simp [k];omega)))
      rw [none hn,mul_zero]
    · simp
  next h =>
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : (device R).go j ≠ P i := by
      intro he
      obtain ⟨l,_,hr⟩ := prev R i j he
      omega
    rw [none hn,mul_zero]

theorem source (x : E) (t : ℝ) (Q : Phase N → PDE.Data ι) (i : Fin N) :
    Reaction.exchange (device R) G b x (t:=t) Q (P i) = reaction R G b x t Q i := by
  ext y
  let v := G.read (b.step t x.2.1,y)
  let a (j) := Q j y * ((device R).k j * v) * flag {P i} ((device R).go j)
  let d (j) := Q j y * ((device R).k j * v + (device R).ω j) * flag {P i} j
  have he (j) : Q j y * flow (device R) G {P i} (j,b.step t x.2.1,y) = a j - d j := by
    have hn : (device R).loss j ≠ P i := by intro h;contradiction
    rw [flow]
    simp only [Channels.marks,none hn,a,d,v]
    ring
  unfold Reaction.exchange
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  have hD : (∑ j, d j) = Q (P i) y * (R.k i*v + R.ω) := by
    rw [Finset.sum_eq_single (P i)]
    · unfold d; rw [one rfl,mul_one];rfl
    · intro j _ hj
      unfold d; rw [none hj,mul_zero]
    · simp
  rw [hD]
  exact congrArg (· - _) (incoming R v (fun j => Q j y) i)

end Machine
end RenewableSelfRevision.Schedule
end

/-! ## Specialization -/
noncomputable section
namespace RenewableSelfRevision.Schedule
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldClosure HistoricalFieldForward HistoricalFieldAudit HistoricalFieldRegular
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
namespace Machine
variable {N : ℕ} (R : Rates N)
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (b : Background X)
    (m : ι → Mode) (c : Phase N → ι → ℝ)
local notation "E" => State (Phase N) X ι
local notation "V" => (ι → ℝ)
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (w : X → Profile K) (hw : Continuous w) (φ : ι → Profile K)
local notation "G₀" => modal μ hk w hw φ
variable [DecidableEq ι] [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    [NeZero N] (f : X)

def initial : State (Phase N) X ι := (P 0,f,0)

local notation "x₀" => initial (N:=N) (ι:=ι) f
local notation "Q₀" => densityAt (device R) b m c μ hk w hw φ (board R) x₀

omit [DecidableEq ι] [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem schedule (i : Fin N) (t : ℝ) (y : V) :
    (Q₀) t (P i) y =
      ∫ p, integrand (device R) G₀ b m c i.val x₀ t.toNNReal p.1 p.2 y ∂base ι i.val := by
  simp only [densityAt,classes,if_pos (reached R i),rep,avg,window,min_self,max_self]
  rfl

omit [DecidableEq ι] [Nonempty ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem law (i : Fin N) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y, (Q₀) t (P i) y = (Reaction.q (device R) G₀ b m c x₀ (P i) t y).toReal :=
  represented (device R) b m c μ hk w hw φ (board R) x₀ (start R) ht (P i)

theorem equation (i : Fin N) {t : ℝ} (ht : 0 < t) :
    ∃ D U DD, PDE.Jet m (c (P i)) ((Q₀) t (P i))
      (reaction R G₀ b x₀ t ((Q₀) t) i) D U DD ∧
        ∀ y, HasDerivAt (fun s => (Q₀) s (P i) y)
          (PDE.op m D DD (reaction R G₀ b x₀ t ((Q₀) t) i) y) t := by
  rw [← source]
  exact pointwise (device R) b m c μ hk w hw φ (board R) x₀ (start R) (reached R i) ht

end Machine
end RenewableSelfRevision.Schedule
end
