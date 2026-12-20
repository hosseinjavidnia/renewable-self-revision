import RenewableSelfRevision.Replacement.Predictable

noncomputable section
namespace RenewableSelfRevision.Replacement
open Filter MeasureTheory Real Set
open scoped Classical
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r p T d : ℝ} {m : ℕ}

theorem bill {a : ℝ} (ha : 0 < a) (d T : ℝ) :
    (if a ≤ T then exp (-(d*a)) else 0) =
    (if a ≤ T then exp (-(d*T)) else 0) +
      ∫ u in Ioc (0:ℝ) T, (Ici a).indicator (fun u => d*exp (-(d*u))) u := by
  rw [setIntegral_indicator measurableSet_Ici,show Ioc (0:ℝ) T ∩ Ici a = Icc a T by
    ext x; exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.trans_le h.1,h.2⟩,h.1⟩⟩]
  split_ifs with h
  · have hd (u : ℝ) : HasDerivAt (fun v => -exp (-(d*v))) (d*exp (-(d*u))) u := by
      convert (((hasDerivAt_id u).const_mul d).neg.exp).neg using 1
      simp only [id_eq, Pi.neg_apply]
      ring
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((show Continuous _ by fun_prop).intervalIntegrable _ _)]
    ring
  simp [Icc_eq_empty_of_lt (lt_of_not_ge h)]

theorem lifetime (τ : Ω → ℝ) (hτ : Measurable τ) (ha : ∀ w, 0 < τ w)
    (hT : 0 ≤ T) (d : ℝ) :
    (∫ w, if τ w ≤ T then exp (-(d*τ w)) else 0 ∂μ) =
      paid T d (fun u => μ.real {w | τ w ≤ u}) := by
  let l := volume.restrict (Ioc (0:ℝ) T)
  let a := fun u : ℝ => d*exp (-(d*u))
  let f := fun (w : Ω) (u : ℝ) => if τ w ≤ u then a u else 0
  have hi : Integrable a l :=
    (show Continuous a by unfold a;fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : Integrable (Function.uncurry f) (μ.prod l) := by
    have hh := (hi.comp_snd μ).indicator (show MeasurableSet {z : Ω × ℝ | τ z.1 ≤ z.2}
      from measurableSet_le (hτ.comp measurable_fst) measurable_snd)
    simpa only [indicator,Function.uncurry,f,mem_setOf_eq] using hh
  have h (w : Ω) : (if τ w ≤ T then exp (-(d*τ w)) else 0) =
      {w | τ w ≤ T}.indicator (fun _ => exp (-(d*T))) w + ∫ u, f w u ∂l := by
    simpa only [indicator,mem_Ici,mem_setOf_eq,f,a,l] using bill (ha w) d T
  have hm (t : ℝ) : MeasurableSet {w | τ w ≤ t} := measurableSet_le hτ measurable_const
  have hc : ∀ u, (∫ w, f w u ∂μ) = d*exp (-(d*u))*μ.real {w | τ w ≤ u} := by
    intro u
    simpa only [f,a,indicator,mem_setOf_eq,smul_eq_mul,mul_comm] using
      integral_indicator_const (μ:=μ) (a u) (hm u)
  simp_rw [h]
  rw [integral_add ((integrable_const _).indicator (hm T)) (show Integrable (fun w => ∫ u, f w u ∂l) μ from hf.integral_prod_left),
    integral_indicator_const _ (hm T),smul_eq_mul,mul_comm,integral_integral_swap hf,paid,
    intervalIntegral.integral_of_le hT]
  simp_rw [hc]
  rfl

def paidEvent (T : ℝ) (τ : Ω → ℝ) :=
  {z : Ω × ℝ | τ z.1 ≤ T ∧ τ z.1 < z.2}

theorem independent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hd : ∀ t ∈ Icc 0 T, ν.real (Ioi t) = exp (-(d*t)))
    (τ : Ω → ℝ) (hτ : Measurable τ) (ha : ∀ w, 0 < τ w)
    (hT : 0 ≤ T) :
    (μ.prod ν).real (paidEvent T τ) =
      paid T d (fun u => μ.real {w | τ w ≤ u}) := by
  have hm : MeasurableSet (paidEvent T τ) :=
    (measurableSet_le (hτ.comp measurable_fst) measurable_const).inter
      (measurableSet_lt (hτ.comp measurable_fst) measurable_snd)
  rw [←integral_indicator_one hm,
    integral_prod ((paidEvent T τ).indicator 1) ((integrable_const (1:ℝ)).indicator hm),
    ←lifetime τ hτ ha hT d]
  apply integral_congr_ae
  filter_upwards with w
  by_cases h : τ w ≤ T
  · rw [if_pos h,←hd (τ w) ⟨(ha w).le,h⟩,←integral_indicator_one measurableSet_Ioi]
    simp [paidEvent,indicator,h]
  simp [paidEvent,indicator,h]

theorem Process.bound (P : Process μ T r p m ι) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (he : ∀ t ∈ Icc 0 T, ν.real (Ioi t) = exp (-(d*t)))
    (τ : Ω → ℝ) (hτ : Measurable τ)
    (ha : ∀ u ∈ Icc 0 T, P.N u = {w | τ w ≤ u}ᶜ)
    (hr : 0 ≤ r) (hd : 0 < d) (hp : p ∈ Icc (0:ℝ) 1) (hT : 0 ≤ T) :
    let k := r*tail (Fintype.card ι) m p
    (μ.prod ν).real (paidEvent T τ) ≤ k/(k+d)*(1-exp (-((k+d)*T))) := by
  have hz (w : Ω) : 0 < τ w := by
    have hh : w ∈ P.N 0 := by simp [P.initial]
    rw [ha 0 ⟨le_rfl,hT⟩] at hh
    exact lt_of_not_ge hh
  have hc (u : ℝ) (hu : u ∈ Icc 0 T) : μ.real {w | τ w ≤ u} = P.cdf u := by
    rw [cdf,ha u hu, measureReal_compl (measurableSet_le hτ measurable_const),
      show μ.real univ = 1 by simp,sub_sub_cancel]
  rw [independent he τ hτ hz hT]
  apply le_trans _ (P.upper hr hd hp hT)
  apply le_of_eq
  rw [paid,paid,hc T ⟨hT,le_rfl⟩]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  exact fun u hu => by simp only [hc u hu]

end RenewableSelfRevision.Replacement
