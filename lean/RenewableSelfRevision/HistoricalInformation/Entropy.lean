import RenewableSelfRevision.Predictor.Processing

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real MeasureTheory InformationTheory Set Filter Topology ProbabilityTheory
open RenewableSelfRevision.Predictor
open scoped ENNReal Classical ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d a : ℝ} {f : X → ℝ}

theorem dual (hk : klDiv μ ν ≤ ENNReal.ofReal d) (hd : 0 ≤ d)
    (hf : Measurable f) (h : ∀ x, |f x| ≤ a) :
    (∫ x, f x ∂μ) + 1 - (∫ x, exp (f x) ∂ν) ≤ d := by
  obtain ⟨hac,hi⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
  have hc := (integrable_rnDeriv_smul_iff hac).mpr (bounded_test (μ:=μ) hf h).1
  have hb := (bounded_test (μ:=ν) hf h).2
  have hu := integral_mono ((hc.add (integrable_const (1:ℝ))).sub hb)
    ((integrable_klFun_rnDeriv_iff hac).mpr hi)
    (fun x => test_le ENNReal.toReal_nonneg (f x))
  rw [integral_sub' (hc.add (integrable_const _)) hb,
    integral_add' hc (integrable_const _),integral_rnDeriv_smul hac,integral_const,
    measureReal_univ_eq_one,one_smul,←toReal_klDiv_eq_integral_klFun hac] at hu
  exact hu.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_eq
    (ENNReal.toReal_ofReal hd))

theorem bounded_mean (ν : Measure X) [IsProbabilityMeasure ν]
    (hf : Measurable f) (h : ∀ x, |f x| ≤ a) :
    (0 < ∫ x, exp (f x) ∂ν) ∧ |log (∫ x, exp (f x) ∂ν)| ≤ a := by
  have hb := (bounded_test (μ:=ν) hf h).2
  have hl := integral_mono (integrable_const _) hb
    (fun x => exp_le_exp.mpr (abs_le.mp (h x)).1)
  have hu := integral_mono hb (integrable_const _)
    (fun x => exp_le_exp.mpr (abs_le.mp (h x)).2)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at hl hu
  have hp := (exp_pos _).trans_le hl
  exact ⟨hp,abs_le.mpr ⟨(le_log_iff_exp_le hp).mpr hl,(log_le_iff_le_exp hp).mpr hu⟩⟩

theorem toll (hk : klDiv μ ν ≤ ENNReal.ofReal d) (hd : 0 ≤ d)
    (hf : Measurable f) (h : ∀ x, |f x| ≤ a) :
    (∫ x, f x ∂μ) ≤ d + log (∫ x, exp (f x) ∂ν) := by
  let z := ∫ x, exp (f x) ∂ν
  have hp : 0 < z := (bounded_mean ν hf h).1
  have hj := dual hk hd (hf.sub_const (log z)) (a:=a+|log z|)
    (fun x => (abs_sub ..).trans (add_le_add (h x) le_rfl))
  rw [integral_sub (bounded_test hf h).1 (integrable_const _),integral_const,
    measureReal_univ_eq_one,one_smul] at hj
  simp_rw [exp_sub,exp_log hp] at hj
  rw [integral_div,show (∫ x, exp (f x) ∂ν) = z from rfl,div_self hp.ne'] at hj
  unfold z at hj
  linarith

theorem chain {u : X → ℝ} (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (hk : klDiv μ ν ≤ ENNReal.ofReal d) (hd : 0 ≤ d)
    (hu : Integrable u μ) (hp : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hl : ∀ᵐ x ∂μ, klDiv (K x) (L x) ≤ ENNReal.ofReal (u x)) :
    klDiv (K ∘ₘ μ) (L ∘ₘ ν) ≤ ENNReal.ofReal (d+∫ x,u x ∂μ) := by
  have hac := (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)).1
  have hkl : K ∘ₘ μ ≪ L ∘ₘ ν := hac.comp (hl.mono fun _ h =>
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).1)
  refine variational_kl hkl ?_
  intro f a hf h
  let z := fun x => ∫ y, exp (f y) ∂L x
  have hm : Measurable (fun x => log (z x)) :=
    (hf.exp.stronglyMeasurable.integral_kernel (κ:=L)).measurable.log
  have hx (x) : 0 < z x ∧ |log (z x)| ≤ a := bounded_mean (L x) hf h
  have hh (x) := (hx x).2
  have ht := dual hk hd hm hh
  simp_rw [fun x => exp_log (hx x).1] at ht
  obtain ⟨ha,ha'⟩ := comp_integral (μ:=μ) K ((bounded_test hf h).1)
  obtain ⟨_,hb'⟩ := comp_integral (μ:=ν) L ((bounded_test hf h).2)
  have he := (bounded_test (μ:=μ) hm hh).1
  have hv := integral_mono_ae ha (hu.add he) ((hl.and hp).mono
    fun _ hx => toll hx.1 hx.2 hf h)
  rw [integral_add' hu he] at hv
  rw [ha',hb',measureReal_univ_eq_one]
  apply ENNReal.ofReal_le_ofReal
  unfold z at ht hv
  linarith

end RenewableSelfRevision.HistoricalInformation
