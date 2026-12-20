import RenewableSelfRevision.EntranceAudit.Exponential
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Integration

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Clock
open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal

theorem laplace {a : ℝ} (ha : 0 < a) :
    (∫ x, Real.exp (-(x/a)) ∂expMeasure 1) = a/(a+1) := by
  change (∫ x, Real.exp (-(x/a)) ∂volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, exponentialPDF 1 x < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm ht]
  have he (x : ℝ) : (exponentialPDF 1 x).toReal • Real.exp (-(x/a)) =
      (Ici (0:ℝ)).indicator (fun y => Real.exp ((-(1+a⁻¹))*y)) x := by
    rcases lt_or_ge x 0 with hx|hx
    · simp [exponentialPDF_of_neg hx,indicator,Set.mem_Ici,hx.not_ge]
    rw [exponentialPDF_of_nonneg hx,ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul,one_mul,one_mul,←Real.exp_add,indicator_of_mem (Set.mem_Ici.mpr hx)]
    congr 1
    ring
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici,←restrict_Ioi_eq_restrict_Ici,
    integral_exp_mul_Ioi (by have := inv_pos.mpr ha; linarith)]
  simp only [mul_zero,Real.exp_zero]
  have hap : 0 < 1+a⁻¹ := by positivity
  field_simp

theorem telescoping {m : ℝ} (hm : 0<m) (n : ℕ) :
    (∏ j ∈ range n, (m+j)/(m+j+1)) = m/(m+n) := by
  induction n with
  | zero => simp [hm.ne']
  | succ n ih =>
    rw [prod_range_succ,ih,Nat.cast_succ,←add_assoc]
    field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {m : ℝ}

def lower (m : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :=
  ∑ j ∈ range n, X j w / (m+j)

theorem compare (hm : 0<m) (hX : iIndepFun X μ) (hc : ∀ i, Measurable (X i))
    (hl : ∀ i, μ.map (X i) = expMeasure 1) (n : ℕ) :
    (∫ w,Real.exp (-lower m X n w) ∂μ) = m/(m+n) := by
  let f (i : ℕ) (x : ℝ) := Real.exp (-(x/(m+i)))
  have hf (i : ℕ) : Measurable (f i) := by unfold f; fun_prop
  have hh (i : ℕ) : (∫ w,f i (X i w) ∂μ) = (m+i)/(m+i+1) := by
    rw [←integral_map (hc i).aemeasurable (hf i).aestronglyMeasurable,hl]
    exact laplace (by positivity)
  have he (w : Ω) : Real.exp (-lower m X n w) = ∏ j : Fin n,f j (X j w) := by
    rw [lower,←sum_neg_distrib,Real.exp_sum]
    exact (Fin.prod_univ_eq_prod_range (fun j => f j (X j w)) n).symm
  simp_rw [he]
  have hi := hX.precomp (g:=fun j : Fin n => j.val) Fin.val_injective
  rw [hi.integral_fun_prod_comp (f:=fun i : Fin n => f i.val)
    (fun i => (hc i).aemeasurable) (fun i => (hf i).aestronglyMeasurable)]
  simp_rw [hh]
  rw [←telescoping hm]
  exact Fin.prod_univ_eq_prod_range (fun j => (m+j)/(m+j+1)) n

variable [IsProbabilityMeasure μ]

theorem unbounded (hm : 0 < m) (hX : iIndepFun X μ) (hc : ∀ i, Measurable (X i))
    (hl : ∀ i, μ.map (X i) = expMeasure 1) :
    ∀ᵐ w ∂μ, ∀ b : ℝ, ∃ n, b < lower m X n w := by
  have he (b : ℕ) : ∀ᵐ w ∂μ, ∃ n, (b:ℝ) < lower m X n w := by
    rw [ae_iff]
    let E := {w | ¬ ∃ n, (b:ℝ) < lower m X n w}
    have hh : MeasurableSet E := by
      have hh' : E = ⋂ n,{w | lower m X n w ≤ (b:ℝ)} := by ext w; simp [E]
      rw [hh']
      refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
      unfold lower
      fun_prop
    have hi (n : ℕ) : μ.real E * Real.exp (-(b:ℝ)) ≤ m/(m+n) := by
      rw [←compare hm hX hc hl n,←smul_eq_mul,←integral_indicator_const _ hh]
      refine integral_mono ((integrable_const _).indicator hh) ?_ ?_
      · by_contra hn
        have hz := integral_undef hn
        rw [compare hm hX hc hl] at hz
        exact (show 0 < m/(m+n) by positivity).ne' hz
      intro w
      by_cases hw : w ∈ E
      · rw [indicator_of_mem hw,Real.exp_le_exp,neg_le_neg_iff]
        exact le_of_not_gt (fun h => hw ⟨n,h⟩)
      rw [indicator_of_notMem hw]
      exact (Real.exp_pos _).le
    have ht : Tendsto (fun n : ℕ => m+n) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_left hm.le) tendsto_natCast_atTop_atTop
    have hn := ge_of_tendsto (ht.const_div_atTop m) (Eventually.of_forall hi)
    have hz : μ.real E = 0 := le_antisymm
      (nonpos_of_mul_nonpos_left hn (Real.exp_pos _)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ E)).mp hz
  filter_upwards [ae_all_iff.mpr he] with w hw b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  obtain ⟨n,hn⟩ := hw k
  exact ⟨n,hk.trans hn⟩

end RenewableSelfRevision.HistoricalFamilyAudit.Clock
