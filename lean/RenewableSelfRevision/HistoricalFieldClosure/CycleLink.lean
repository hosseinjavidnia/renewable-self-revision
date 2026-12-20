import RenewableSelfRevision.HistoricalFieldClosure.CycleLower

/-! Exact-count terms form a common submeasure for the physical kernel.
The common mass retains the Gaussian endpoint density and the no-extra-jump term. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]
variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

theorem origin : ∀ᵐ w ∂Noise.law ι, Noise.z m w 0 = 0 := by
  have he (i : ι) : ∀ᵐ w ∂Noise.law ι, w i 0 = 0 :=
    (measurePreserving_eval (fun _ : ι => Noise.BM) i).quasiMeasurePreserving.ae
      (Wiener.starts_zero scalar)
  filter_upwards [ae_all_iff.mpr he] with w hw
  ext i
  have h : (m i).U 0 = 0 := by ext; simp [Mode.U]
  simp [Noise.z,Noise.term,h,hw]

theorem P_event (x : E ι) {A : Set (E ι)} (hA : MeasurableSet A) :
    P m c G hr 1 x A =
      ∫⁻ w, (L m c G hr).total 1 ((0,w),x) (Prod.snd ⁻¹' A) ∂Noise.law ι := by
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have e := (proc m c G hr).P_test (Noise.law ι) 1 x hf
  have he (z : H ι) : A.indicator (fun _ => (1:ℝ≥0∞)) z.2 =
      (Prod.snd ⁻¹' A).indicator (fun _ => (1:ℝ≥0∞)) z := rfl
  simp_rw [(proc m c G hr).conditional_test _ _ _ hf,he] at e
  simpa only [lintegral_indicator hA,lintegral_indicator (measurable_snd hA),
    lintegral_const,one_mul,Measure.restrict_apply_univ] using e

theorem include_sector {A : Set (E ι)} (hA : MeasurableSet A)
    (n : ℕ) (i : Fin 6) (y B : ι → ℝ) :
    (∫⁻ w in Noise.good m B, term m c G hr A n i y 0 w ∂Noise.law ι) ≤
      P m c G hr 1 (embed i y) A := by
  rw [P_event _ _ _ _ _ hA]
  refine le_trans (setLIntegral_le_lintegral _ _) (lintegral_mono_ae ?_)
  filter_upwards [origin m] with w hw
  rw [term,point,hw,add_zero,Interlace.total,Kernel.sum_apply' _ _ (measurable_snd hA)]
  exact ENNReal.summable.le_tsum n (fun _ _ => zero_le _)

theorem reach (i j : Fin 6) : ∃ n : ℕ, n ≤ 5 ∧ rotate i n = j := by
  have e : ∀ i j : Fin 6, ∃ n : Fin 6, rotate i n.val = j := by decide
  obtain ⟨n,h⟩ := e i j
  exact ⟨n.val,by omega,h⟩

include hr in
theorem weight_factor {η : ℝ} (he : 0 < η) {n : ℕ} (hn : n ≤ 5) (B : ι → ℝ) :
    (ENNReal.ofReal (1/6) ^ 5) * floorDensity m B r η ≤
      coeff r η 0 n * Noise.lower m B := by
  have h6 : ENNReal.ofReal (1/6) ^ 5 ≤ ENNReal.ofReal (1/6) ^ n :=
    pow_le_pow_of_le_one (zero_le _) (by norm_num) hn
  have h1 : ENNReal.ofReal (min 1 (r*η)) ^ 5 ≤ ENNReal.ofReal (r*η) ^ n := by
    refine le_trans (pow_le_pow_of_le_one (zero_le _) ?_ hn) ?_
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one
    exact pow_le_pow_left₀ (zero_le _) (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
  have h0 := le_min (show (0:ℝ) ≤ 1 by norm_num) (mul_pos hr he).le
  rw [floorDensity,floorWeight,ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_pow h0,
    coeff,sub_zero,mul_one,mul_pow,Noise.lower]
  refine le_trans (mul_le_mul' h6 (mul_le_mul' le_rfl
    (mul_le_mul' (mul_le_mul' le_rfl h1) le_rfl))) ?_
  exact le_of_eq (by ac_rfl)

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
