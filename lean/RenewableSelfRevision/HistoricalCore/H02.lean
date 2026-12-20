import RenewableSelfRevision.Boundary.Wait

/-! H02. Independent latent failure after permanent loss of a signal.
A rule may also receive the loss time and independent random bits. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Hidden
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Classical

variable {f t ℓ : ℝ}

theorem residual (hf : 0 < f) (ht : 0 < t) :
    (expMeasure f).real (Ioi t) = exp (-(f*t)) ∧
    exp (-(f*t)) ∈ Ioo (0:ℝ) 1 := by
  rw [measureReal_def,Remote.Entry.tail hf ht.le,ENNReal.toReal_ofReal (exp_pos _).le]
  exact ⟨rfl,exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hf ht))⟩

theorem pointRisk (hf : 0 < f) (ht : 0 < t) (choice : Prop) :
    let p := exp (-(f*t))
    0 < min p (1-p) ∧ min p (1-p) ≤
      (expMeasure f).real {u | ¬ (choice ↔ t < u)} := by
  obtain ⟨hv,hl,hr⟩ := residual hf ht
  refine ⟨lt_min hl (sub_pos.mpr hr),?_⟩
  letI := isProbabilityMeasure_expMeasure hf
  by_cases h : choice
  · rw [show {u : ℝ | ¬ (choice ↔ t < u)} = (Ioi t)ᶜ by ext; simp [h],
      measureReal_compl measurableSet_Ioi,measureReal_univ_eq_one,hv]
    exact min_le_right _ _
  rw [show {u : ℝ | ¬ (choice ↔ t < u)} = Ioi t by ext; simp [h],hv]
  exact min_le_left _ _

/-- X may include the whole prior path, time of onset and the observer's
randomness. Y can be the entire observed function of time and test scope.
All observations are unchanged upon varying the final delay. -/
theorem blind {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
    (age : X → ℝ) (seen : X → ℝ → Y) (rule : Y → Prop)
    (hf : 0 < f) (hpos : μ {x | 0 < age x} ≠ 0)
    (hblind : ∀ x, 0 < age x → ∀ u v, seen x u = seen x v) :
    ¬∀ᵐ z ∂μ.prod (expMeasure f),
       0 < age z.1 → (rule (seen z.1 z.2) ↔ age z.1 < z.2) := by
  letI := isProbabilityMeasure_expMeasure hf
  intro h
  have hh := Measure.ae_ae_of_ae_prod h
  apply hpos
  apply measure_mono_null _ (ae_iff.mp hh)
  intro x hx h'
  have hu : ∀ᵐ u ∂expMeasure f, rule (seen x 0) ↔ age x < u := by
    filter_upwards [h'] with u hu
    rw [hblind x hx 0 u]
    exact hu hx
  have hzero := ae_iff.mp hu
  have hr := pointRisk hf hx (rule (seen x 0))
  have hm := hr.1.trans_le hr.2
  rw [measureReal_def,hzero,ENNReal.toReal_zero] at hm
  exact lt_irrefl _ hm

theorem onset (hl : 0 < ℓ) (ht : 0 < t) :
    expMeasure ℓ {s | 0 < t-s} ≠ 0 := by
  letI := isProbabilityMeasure_expMeasure hl
  have hp : 0 < (expMeasure ℓ).real (Iic (t/2)) := by
    rw [←cdf_eq_real,cdf_expMeasure_eq hl,if_pos (half_pos ht).le]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hl (half_pos ht))))
  intro h
  have hv := measure_mono_null (show Iic (t/2) ⊆ {s | 0 < t-s} from
    fun _ hs => sub_pos.mpr ((mem_Iic.mp hs).trans_lt (half_lt_self ht))) h
  rw [measureReal_def,hv,ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

def live (t : ℝ) := {u : ℝ × ℝ | u.1 ∈ Ioc 0 t ∧ t-u.1 < u.2}

theorem active (hl : 0 < ℓ) (hf : 0 < f) (ht : 0 < t) :
    ((expMeasure ℓ).prod (expMeasure f)).real (live t) =
       ∫ s in (0:ℝ)..t, ℓ * exp (-(ℓ*s)) * exp (-(f*(t-s))) := by
  letI := isProbabilityMeasure_expMeasure hf
  have hs : MeasurableSet (live t) :=
    (measurable_fst measurableSet_Ioc).inter
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
  let g := fun x => expMeasure f (Prod.mk x ⁻¹' live t)
  have hg : Measurable g := measurable_measure_prodMk_left hs
  have eq : exponentialPDF ℓ * g = (Ioc 0 t).indicator
      (fun s => ENNReal.ofReal (ℓ * exp (-(ℓ*s)) * exp (-(f*(t-s))))) := by
    funext x
    rw [Pi.mul_apply]
    by_cases h : x ∈ Ioc 0 t
    · have he : Prod.mk x ⁻¹' live t = Ioi (t-x) := by
        ext v
        exact and_iff_right h
      unfold g
      rw [he,indicator_of_mem h,Remote.Entry.tail hf (sub_nonneg.mpr h.2),
        exponentialPDF_of_nonneg h.1.le,←ENNReal.ofReal_mul (by positivity)]
    have he : Prod.mk x ⁻¹' live t = ∅ := by
      exact eq_empty_of_forall_notMem (fun _ hx => h hx.1)
    simp [g,he,indicator_of_notMem h]
  rw [measureReal_def,Measure.prod_apply hs,intervalIntegral.integral_of_le ht.le]
  change (∫⁻ x, g x ∂volume.withDensity (exponentialPDF ℓ)).toReal = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (Remote.Entry.density _) hg,eq,
    lintegral_indicator measurableSet_Ioc,integral_eq_lintegral_of_nonneg_ae]
  · exact Eventually.of_forall (fun _ => mul_nonneg (mul_nonneg hl.le (exp_pos _).le)
      (exp_pos _).le)
  · exact Continuous.aestronglyMeasurable (by fun_prop)

theorem occupancy (hl : 0 < ℓ) (hf : 0 < f) (ht : 0 < t) :
    ((expMeasure ℓ).prod (expMeasure f)).real (live t) =
      if f = ℓ then ℓ*t*exp (-(ℓ*t))
      else ℓ * (exp (-(ℓ*t)) - exp (-(f*t))) / (f-ℓ) := by
  rw [active hl hf ht]
  have hw (s : ℝ) : ℓ * exp (-(ℓ*s)) * exp (-(f*(t-s))) =
      (ℓ * exp (-(f*t))) * exp ((f-ℓ)*s) := by
    rw [mul_assoc,←exp_add,mul_assoc,←exp_add]
    congr 2
    ring
  simp_rw [hw]
  split
  · rename_i h
    subst f
    simp
    ring
  rename_i h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (sub_ne_zero.mpr h),
    integral_exp,mul_zero,exp_zero,smul_eq_mul]
  have he : exp (-(ℓ*t)) = exp (-(f*t)) * exp ((f-ℓ)*t) := by
    rw [←exp_add]
    congr 1
    ring
  rw [he]
  ring

theorem activePositive (hl : 0 < ℓ) (hf : 0 < f) (ht : 0 < t) :
    0 < ((expMeasure ℓ).prod (expMeasure f)).real (live t) := by
  letI := isProbabilityMeasure_expMeasure hf
  letI := isProbabilityMeasure_expMeasure hl
  have hh : Ioc 0 t ×ˢ Ioi t ⊆ live t := by
    intro w hw
    exact ⟨hw.1,(sub_le_self t hw.1.1.le).trans_lt hw.2⟩
  apply lt_of_lt_of_le _ (measureReal_mono hh)
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,Remote.Entry.tail hf ht.le,
    ENNReal.toReal_ofReal (exp_pos _).le]
  apply mul_pos _ (exp_pos _)
  rw [←measureReal_def,show Ioc (0:ℝ) t = Iic t \ Iic 0 by ext; simp [and_comm],
    measureReal_diff (Iic_subset_Iic.mpr ht.le) measurableSet_Iic,
    ←cdf_eq_real,←cdf_eq_real,cdf_expMeasure_eq hl,cdf_expMeasure_eq hl,if_pos ht.le,
    if_pos le_rfl,mul_zero,neg_zero,exp_zero,sub_self,sub_zero]
  exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hl ht)))

def observations {Y : Type*} (prior : ℝ → Y) (A F : Y) (s u x : ℝ) :=
  if x < s then prior x else if x < s+u then A else F

theorem obstruction {Y : Type*} (prior : ℝ → Y) {A F : Y} (h : A = F)
    (rule : (ℝ → Y) → Prop) (hl : 0 < ℓ) (hf : 0 < f) (ht : 0 < t) :
    ¬∀ᵐ z ∂(expMeasure ℓ).prod (expMeasure f),
       0 < t-z.1 → (rule (observations prior A F z.1 z.2) ↔ t-z.1 < z.2) := by
  apply blind _ (fun s => t-s) (observations prior A F) rule hf (onset hl ht)
  intro x _ v w
  ext u
  simp [observations,h]

end RenewableSelfRevision.HistoricalCore.Hidden
