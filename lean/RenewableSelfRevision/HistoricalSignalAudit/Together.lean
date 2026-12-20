import RenewableSelfRevision.HistoricalSignalAudit.Bursts
import RenewableSelfRevision.HistoricalSignalAudit.Rewards

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Activation
open HistoricalFieldAudit MeasureTheory ProbabilityTheory Set Real Circle
open scoped ENNReal NNReal Classical

def route (D μ b a : ℝ) (T : ℝ≥0) :=
  exp (-(μ*T))*(1-4*exp (-(b^2/(4*D*T))))*(1-exp (-(a*T)))

variable {p b D μ a k : ℝ} {T : ℝ≥0} {J B : Set ℝ}

theorem positive (hd : 0 < D) (ht : 0 < T) (ha : 0 < a) (hs : (T:ℝ) < radius D b) :
    0 < route D μ b a T :=
  mul_pos (mul_pos (exp_pos _) (small hd ht hs))
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht))))

variable {W : Type*} [MeasurableSpace W] {M : Measure W} [IsProbabilityMeasure M]
    {Y : W → ℝ × Ω} {H : W → ℝ} {x : ℝ}

theorem run (hp : 0 < p) (hd : 0 < D) (hb : 0 < b) (ht : 0 < T)
    (ha : 0 < a) (hm : 0 < μ) (hs : (T:ℝ) < radius D b)
    (hj : ∀ z : ℝ,|z| < b → toIcoMod hp 0 (x+z) ∈ J)
    (hy : MeasurePreserving Y M ((expMeasure μ).prod gaussianLimit))
    (hh : ∀ w,(T:ℝ) < (Y w).1 → (∀ t ≤ T,angle hp D x t (Y w).2 ∈ J) → a*T ≤ H w) :
    route D μ b a T ≤ (M.prod (expMeasure 1)).real (occurs H) := by
  let G := Ioi (T:ℝ) ×ˢ safe (b/√(2*D)) T
  have hg : MeasurableSet G := measurableSet_Ioi.prod (measurable_safe _ _)
  have he := guard hd hb ht hm
  have hx : M.real (Y ⁻¹' G) = ((expMeasure μ).prod gaussianLimit).real G := by
    rw [measureReal_def,hy.measure_preimage hg.nullMeasurableSet];rfl
  apply ringing (mul_pos ha (show 0 < (T:ℝ) from ht)).le
    (mul_pos (exp_pos _) (small hd ht hs)).le (he.trans_eq hx.symm)
  intro w hw
  exact hh w hw.1 (fun _ hu => inArc hp hd hj hw.2 hu)

variable {S : Type*} [MeasurableSpace S] [Fintype S] [Nonempty S] [MeasurableSingletonClass S]
    {η : Measure (S × ℝ)} [IsFiniteMeasure η] {f : S × ℝ → ℝ}

theorem joined (hp : 0 < p) (hd : 0 < D) (hb : 0 < b) (ht : 0 < T)
    (ha : 0 < a) (hm : 0 < μ) (hs : (T:ℝ) < radius D b)
    (s : S) (hx : MeasurableSet B) (hv : 0 < volume (B ∩ Ico 0 p))
    (hj : ∀ x ∈ B,∀ z : ℝ,|z| < b → toIcoMod hp 0 (x+z) ∈ J)
    (hk : 0 < k) (hmix : ∀ A : Set (S × ℝ), MeasurableSet A →
        ENNReal.ofReal k * Mixture.uniform S p A ≤ η A)
    (hy : MeasurePreserving Y M ((expMeasure μ).prod gaussianLimit))
    (path : ℝ → W → ℝ)
    (hh : ∀ x ∈ B,∀ w,(T:ℝ) < (Y w).1 →
      (∀ t ≤ T,angle hp D x t (Y w).2 ∈ J) → a*T ≤ path x w)
    (hi : Integrable f η)
    (hf : ∀ x ∈ B,(M.prod (expMeasure 1)).real (occurs (path x)) ≤ f (s,x)) :
    let U := {s} ×ˢ B
    let r := k*(Mixture.uniform S p).real U*route D μ b a T
    0 < r ∧ r ≤ ∫ y in U,f y ∂η := by
  let U := {s} ×ˢ B
  have hu : MeasurableSet U := (measurableSet_singleton s).prod hx
  letI := Mixture.normalized (S:=S) hp
  have hv' : 0 < (Mixture.uniform S p).real U :=
    ENNReal.toReal_pos (Mixture.positive hp s hx hv).ne' (measure_ne_top _ _)
  have hm' := ENNReal.toReal_mono (measure_ne_top η U) (hmix U hu)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hk.le] at hm'
  have hr := positive (μ:=μ) hd ht ha hs
  refine ⟨mul_pos (mul_pos hk hv') hr,block hu hm' hr.le hi ?_⟩
  rintro ⟨i,x⟩ ⟨hi',hx'⟩
  have he : i=s := hi'
  subst i
  exact (run hp hd hb ht ha hm hs (hj x hx') hy (hh x hx')).trans (hf x hx')

end RenewableSelfRevision.HistoricalSignalAudit.Activation
