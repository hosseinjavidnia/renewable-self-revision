import RenewableSelfRevision.HistoricalTransitionAudit.CycleTime

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Contacts
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Ω → ℝ≥0∞}
    {S : Type} [Fintype S] {G : Matrix S S ℝ}

theorem finiteHit (hm : Measurable τ) (hk : Killed G) (hu : IsUnit (-G).det) (i : S)
    (hs : ∀ t ≥ 0,μ.real {w | ENNReal.ofReal t < τ w} = ∑ j,flow G t i j) :
    (∀ᵐ w ∂μ,τ w ≠ ⊤) ∧
    (∫⁻ w,τ w ∂μ) = ENNReal.ofReal (((-G)⁻¹ *ᵥ (fun _ => 1)) i) := by
  obtain ⟨hi,ha⟩ := HistoricalSignalAudit.Occupation.computed hu hk i (fun _ => 1)
  have he (t : ℝ) (ht : t∈Ioi (0:ℝ)) :
      μ {w | ENNReal.ofReal t < τ w} =
        ENNReal.ofReal ((flow G t *ᵥ (fun _ => 1)) i) := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _),←measureReal_def,hs t ht.le]
    simp [mulVec,dotProduct]
  have hf : ∀ᵐ w ∂μ,τ w ≠ ⊤ := by
    apply ae_iff.mpr
    by_contra ht
    have hh : (∫⁻ _ in Ioi (0:ℝ),μ {w | ¬τ w ≠ ⊤}) ≤
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((flow G t *ᵥ (fun _ => 1)) i) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
      rw [←he t h]
      exact measure_mono (fun w hw => show ENNReal.ofReal t < τ w by
        rw [not_not.mp hw];exact ENNReal.ofReal_lt_top)
    rw [setLIntegral_const,Real.volume_Ioi,ENNReal.mul_top ht] at hh
    exact (hi.lintegral_lt_top).not_ge hh
  refine ⟨hf,?_⟩
  have hv : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi (0:ℝ)))]
      (fun t => (flow G t *ᵥ (fun _ => 1)) i) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht =>
      Flux.sign hk (fun _ => zero_le_one) i t ht.le)
  rw [show (∫⁻ w,τ w ∂μ) = ∫⁻ w,ENNReal.ofReal (τ w).toReal ∂μ from
      lintegral_congr_ae (hf.mono fun _ h => (ENNReal.ofReal_toReal h).symm),
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    hm.ennreal_toReal.aemeasurable,←ha,ofReal_integral_eq_lintegral_ofReal hi hv]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [←he t ht]
  apply measure_congr
  filter_upwards [hf] with w hw
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal ht.le hw).symm

theorem completed {s d k : ℝ} (hs : 0<s) (hd : 0<d) (hk : 0<k)
    (hm : Measurable τ)
    (hh : ∀ t ≥ 0,μ.real {w | ENNReal.ofReal t < τ w} = ∑ j,flow (-loss s d) t 0 j)
    {T : Ω → ℝ} (ht : Measurable T) (hn : ∀ᵐ w ∂μ,0≤T w)
    (hc : ∀ t > 0,μ.real {w | T w ≤ t} = Hardware.Bearing.traverse k 4 t) :
    let a := s/(s+d)
    (∀ᵐ w ∂μ,τ w ≠ ⊤) ∧
    (∫⁻ w,τ w+ENNReal.ofReal (T w) ∂μ) =
      ENNReal.ofReal ((1/s+(1+a+a^2)/(s+d))/a^3 + 4/k) := by
  have hh' : IsUnit (-(-loss s d)).det := by rw [neg_neg]; exact unit hs hd
  obtain ⟨hf,he⟩ := finiteHit (G:=-loss s d) (μ:=μ) hm (killed hs hd)
    (by convert hh' using 1; congr! 2) 0 hh
  rw [neg_neg] at he
  have hw : (∫⁻ w,τ w ∂μ)=ENNReal.ofReal (((loss s d)⁻¹ *ᵥ (fun _ => 1)) 0) := by convert he using 1; congr! 10
  rw [mean hs hd] at hw
  refine ⟨hf,?_⟩
  rw [lintegral_add_left hm,hw,finiteCycle hk ht hn hc]
  exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end RenewableSelfRevision.HistoricalTransitionAudit.Contacts
