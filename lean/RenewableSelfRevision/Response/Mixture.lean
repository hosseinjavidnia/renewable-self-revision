import RenewableSelfRevision.Response.Detection
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {z δ w α : ℝ}

namespace Assay
variable (T : Assay μ F) (ν : Measure ℝ) [IsProbabilityMeasure ν]

def mix (n : ℕ) (ω : Ω) := ∫ z, T.wealth z n ω ∂ν

theorem wealth_joint {m₀ : MeasurableSpace Ω} {n : ℕ} (hm : F n ≤ m₀) :
    Measurable[@Prod.instMeasurableSpace Ω ℝ m₀ _] (fun p : Ω × ℝ => T.wealth p.2 n p.1) :=
  ((measurable_snd.mul (((T.total_measurable n).mono hm le_rfl).comp measurable_fst)).sub
    (((((T.count_measurable n).mono hm le_rfl).comp measurable_fst).mul
      (measurable_snd.pow_const 2)).div_const 2)).exp

theorem mix_seen (n : ℕ) : StronglyMeasurable[F n] (T.mix ν n) :=
  @StronglyMeasurable.integral_prod_right Ω ℝ ℝ (F n) _ ν _ _ _ (fun ω z => T.wealth z n ω)
    (T.wealth_joint (n:=n) le_rfl).stronglyMeasurable

theorem integrable_wealth (hν : ∀ᵐ z ∂ν, 0 ≤ z) (n : ℕ) (ω : Ω) :
    Integrable (fun z => T.wealth z n ω) ν := by
  apply Integrable.of_bound (C:=exp (n/2))
  · unfold wealth evidence
    fun_prop
  filter_upwards [hν] with z hz
  rw [Real.norm_eq_abs]
  exact T.wealth_bound n ω hz

theorem product_integrable (hν : ∀ᵐ z ∂ν, 0 ≤ z) (n : ℕ)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] :
    Integrable (Function.uncurry (fun ω z => T.wealth z n ω)) (ρ.prod ν) := by
  apply Integrable.of_bound ((T.wealth_joint (F.le n)).aestronglyMeasurable) (exp (n/2))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hν] with p hp
  rw [Real.norm_eq_abs]
  exact T.wealth_bound n p.1 hp

variable [IsProbabilityMeasure μ]

theorem mix_super (h : T.Null) (hν : ∀ᵐ z ∂ν, 0 ≤ z) :
    Supermartingale (T.mix ν) F μ := by
  refine supermartingale_of_setIntegral_succ_le (T.mix_seen ν) (fun n =>
    (T.product_integrable ν hν n μ).integral_prod_left) ?_
  intro n A hA
  have he := T.product_integrable ν hν (n+1) (μ.restrict A)
  have hf := T.product_integrable ν hν n (μ.restrict A)
  unfold mix
  rw [integral_integral_swap he,integral_integral_swap hf]
  apply integral_mono_ae he.integral_prod_right hf.integral_prod_right
  filter_upwards [hν] with z hz
  exact (T.wealth_super h hz).setIntegral_le (Nat.le_succ n) hA

theorem mix_crossing (h : T.Null) (hν : ∀ᵐ z ∂ν, 0 ≤ z) (ha : 0 < α) :
    μ.real {ω | ∃ n, 1/α ≤ T.mix ν n ω} ≤ α := by
  have hh := ville_nat (T.mix_super ν h hν) (show 0 < 1/α by positivity)
    (fun _ _ => integral_nonneg (fun _ => (exp_pos _).le))
    (by simp [mix,wealth,evidence,total,count,retained,integral_const,measureReal_univ_eq_one])
  simpa using hh


def band (δ : ℝ) := Icc (δ/4) (δ/2)

theorem evidence_lower (hδ : 0 < δ) {n s : ℝ} (hn : 0 ≤ n) (hs : n*δ/2 ≤ s)
    (hz : z ∈ band δ) : exp (3*n*δ^2/32) ≤ evidence s n z := by
  apply exp_le_exp.mpr
  have hh := mul_nonneg (sub_nonneg.mpr hz.1) (show 0 ≤ 3*δ/4-z by linarith [hz.2])
  linarith [mul_nonneg hn hh,mul_le_mul_of_nonneg_left hs (show 0 ≤ z by linarith [hz.1])]

theorem wealth_split (s t n m z : ℝ) :
    evidence (s+t) (n+m) z = evidence s n z * evidence t m z := by
  unfold evidence
  rw [← exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure μ] in
theorem history_lower (hν : ∀ᵐ z ∂ν, 0 ≤ z) (hδ : 0 < δ)
    {n : ℝ} (hn : 0 ≤ n) (k l : ℕ) (ω : Ω)
    (hc : T.count l ω - T.count k ω = n)
    (hs : n*δ/2 ≤ T.total l ω-T.total k ω) :
    (∫ z in band δ, T.wealth z k ω ∂ν)*exp (3*n*δ^2/32) ≤ T.mix ν l ω := by
  refine le_trans ?_ (setIntegral_le_integral (s:=band δ)
    (T.integrable_wealth ν hν l ω) (Eventually.of_forall fun _ => (exp_pos _).le))
  rw [← integral_mul_const]
  apply setIntegral_mono_on ((T.integrable_wealth ν hν k ω).mul_const _).integrableOn
    (T.integrable_wealth ν hν l ω).integrableOn measurableSet_Icc
  intro z hz
  have hh := mul_le_mul_of_nonneg_left (evidence_lower hδ hn hs hz)
    (show 0 ≤ T.wealth z k ω from (exp_pos _).le)
  rw [wealth,←wealth_split,←hc,add_sub_cancel,add_sub_cancel,hc] at hh
  exact hh

omit [IsProbabilityMeasure μ] in
theorem mix_lower (hν : ∀ᵐ z ∂ν, 0 ≤ z) (hδ : 0 < δ)
    {n : ℝ} (hn : 0 ≤ n) (k : ℕ) (ω : Ω)
    (hc : T.count k ω = n) (hs : n*δ/2 ≤ T.total k ω) :
    ν.real (band δ)*exp (3*n*δ^2/32) ≤ T.mix ν k ω := by
  have hh := T.history_lower ν hν hδ hn 0 k ω (by simpa [count,retained] using hc)
    (by simpa [total] using hs)
  simpa [wealth,evidence,count,total,retained,setIntegral_const] using hh

omit [IsProbabilityMeasure ν] in
theorem mix_threshold (hδ : 0 < δ) (hα : 0 < α) (hπ : 0 < ν.real (band δ))
    {n : ℝ} (hn : 32/(3*δ^2)*(log (2/α)+log (1/ν.real (band δ))) ≤ n) :
    2/α ≤ ν.real (band δ)*exp (3*n*δ^2/32) := by
  rw [←mul_div_right_comm,div_le_iff₀ (by positivity)] at hn
  rw [←div_le_iff₀' hπ,←log_le_iff_le_exp (by positivity),
    log_div (by positivity) hπ.ne']
  rw [one_div,log_inv] at hn
  linarith

theorem mix_power (hν : ∀ᵐ z ∂ν, 0 ≤ z) (hδ : 0 < δ) (hw : 0 < w) (h : T.Drift δ w)
    (hα : 0 < α) (hπ : 0 < ν.real (band δ)) {n : ℝ}
    (hn : 32/(3*δ^2)*(log (2/α)+log (1/ν.real (band δ))) ≤ n)
    {v : ℕ → Ω → ℝ} (hv : ∀ k ω, T.count k ω = n → T.mix ν k ω/2 ≤ v k ω) :
    μ.real (T.miss n (fun k ω => 1/α ≤ v k ω)) ≤ exp (-(n*δ^2/(2*w^2))) := by
  refine T.detection hδ hw h n _ (fun k ω he hs => ?_)
  have hp : 0 ≤ n := he ▸ retained_nonneg T.toTrials k ω
  have hh := (mix_threshold ν hδ hα hπ hn).trans (T.mix_lower ν hν hδ hp k ω he hs)
  rw [show 2/α = 2*(1/α) by ring] at hh
  linarith [hv k ω he]

theorem certified (h : T.Null) (hν : ∀ᵐ z ∂ν, 0 ≤ z) (ha : 0 < α)
    {v : ℕ → Ω → ℝ} (hv : ∀ k ω, v k ω ≤ T.mix ν k ω) :
    μ.real {ω | ∃ n, 1/α ≤ v n ω} ≤ α := by
  refine (measureReal_mono ?_).trans (T.mix_crossing ν h hν ha)
  exact fun ω ⟨n,hn⟩ => ⟨n,hn.trans (hv n ω)⟩

theorem power_interpretation {n : ℝ} {P : ℕ → Ω → Prop} {B : ℝ}
    (h : μ.real (T.miss n P) ≤ B) :
    μ.real {ω | ∃ k, T.count k ω = n}-B ≤ μ.real {ω | ∃ k, P k ω} := by
  have hh : {ω | ∃ k, T.count k ω = n} ⊆ {ω | ∃ k, P k ω} ∪ T.miss n P := by
    rintro ω ⟨k,hk⟩
    by_cases hp : P k ω
    · exact Or.inl ⟨k,hp⟩
    exact Or.inr ⟨k,hk,hp⟩
  linarith [(measureReal_mono (μ:=μ) hh).trans (measureReal_union_le _ _)]


end Assay
end RenewableSelfRevision.Response


