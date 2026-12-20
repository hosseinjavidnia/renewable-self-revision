import RenewableSelfRevision.HistoricalFamilyAudit.Shared

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Shared
open MeasureTheory ProbabilityTheory Filter Set Finset Topology Real
variable {Θ W : Type*} [MeasurableSpace Θ] [MeasurableSpace W]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Measure W} [IsProbabilityMeasure P]
    {e : ℕ → W → Bool}

theorem one (h : ∀ i, Measurable (e i))
    (p : ∀ i, P.real {w | e i w=true}=1/2) (n : ℕ) :
    (∫ w,majorant (e n w) ∂P) = 199/200 := by
  let B := {w | e n w=true}
  have hm : MeasurableSet B := h n (measurableSet_singleton true)
  have he (w : W) : majorant (e n w) = B.indicator (fun _ => (85/100:ℝ)) w + 57/100 := by
    cases hh : e n w <;> norm_num [B,indicator,hh,majorant]
  simp_rw [he]
  rw [integral_add ((integrable_const _).indicator hm) (integrable_const _),
    integral_indicator_const _ hm,integral_const,measureReal_univ_eq_one,one_smul,smul_eq_mul]
  change P.real {w | e n w=true}* _ + _ = _
  rw [p]
  norm_num

theorem combined (h : ∀ i, Measurable (e i))
    (p : ∀ i, P.real {w | e i w=true}=1/2) (hi : iIndepFun e P) (n : ℕ) :
    (∫ w,∏ i ∈ range n,majorant (e i w) ∂P) = (199/200)^n := by
  have he (w : W) : (∏ i ∈ range n,majorant (e i w)) =
      ∏ i : Fin n,majorant (e i w) :=
    (Fin.prod_univ_eq_prod_range (fun i => majorant (e i w)) n).symm
  simp_rw [he]
  rw [(hi.precomp (g:=fun j : Fin n => j.val) Fin.val_injective).integral_fun_prod_comp
    (f:=fun _ => majorant) (fun i => (h i).aemeasurable)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable)]
  simp [one h p,div_pow]

/-- Integrate only after conditioning on the whole common environment.
This explicit finite-n bound avoids any infinite-horizon IID approximation. -/
theorem geometric (N : W → ℕ → Θ → ℕ) (h0 : ∀ w r, N w 0 r=1)
    (hm : ∀ w n,Measurable (N w n))
    (step : ∀ w n z,z ∈ Set.Icc (0:ℝ) 1 →
      transform ν (N w) (n+1) z = transform ν (N w) n (1-exp (m (e n w)*(-z))))
    (h : ∀ i, Measurable (e i))
    (p : ∀ i, P.real {w | e i w=true}=1/2) (hi : iIndepFun e P) (n : ℕ) :
    (∫ w,ν.real {r | N w n r≠0} ∂P) ≤ (199/200)^n := by
  rw [←combined h p hi n]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    ?_ (ae_of_all _ fun w => bound (N w) (fun j => e j w) (h0 w) (hm w) (step w) n)
  by_contra hn
  have hz := integral_undef hn
  rw [combined h p hi] at hz
  exact (by positivity : 0 < (199/200:ℝ)^n).ne' hz

theorem extinction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → Set Ω) (h : ∀ n,μ.real (G n) ≤ (199/200)^n) :
    ∀ᵐ w ∂μ, ∃ n,w ∉ G n := by
  have hu : μ.real (⋂ n,G n) ≤ 0 := by
    exact ge_of_tendsto
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 199/200) (by norm_num))
      (Eventually.of_forall (fun n => (measureReal_mono (iInter_subset G n)).trans (h n)))
  have hz := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (le_antisymm hu measureReal_nonneg)
  rw [ae_iff]
  convert hz using 2
  ext w
  simp

end RenewableSelfRevision.HistoricalFamilyAudit.Shared
