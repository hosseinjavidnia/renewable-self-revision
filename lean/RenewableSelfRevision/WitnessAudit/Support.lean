import RenewableSelfRevision.WitnessAudit.Joint
noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Joint
open MeasureTheory Ambient
open scoped ENNReal Fin.CommRing Fin.NatCast
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q p a : ℝ} {μ : Measure X} {Y : Ω → X} {H : Ω → ℝ} {ν : X → Measure Ω}
  {f : Test X}

omit [MeasurableSpace X] in
theorem sum_zero (hq : 0 < q) (hu : p < 1) (ha : 0 < a) (n : ℕ) (i : Phase) (x : X) :
    sum q p a f n i x = 0 ↔ ∀ j k, f j k x = 0 := by
  constructor
  · intro h j k
    have hj := (mul_eq_zero.mp (ENNReal.tsum_eq_zero.mp h j)).resolve_left
      (support hq hu n j).ne'
    have hk := (mul_eq_zero.mp (ENNReal.tsum_eq_zero.mp hj (k-i).val)).resolve_left
      (positive ha _).ne'
    rwa [Fin.cast_val_eq_self,add_sub_cancel] at hk
  intro h
  simp [sum,h]

theorem total_zero (hq : 0 < q) (hf : Check f) :
    total q μ f = 0 ↔ ∀ j k, (∫⁻ x, f j k x ∂μ) = 0 := by
  have he (n : ℕ) : (∫⁻ x, ∑' i, f n i x ∂μ) = ∑' i, ∫⁻ x, f n i x ∂μ :=
    lintegral_tsum (fun i => (hf n i).aemeasurable)
  unfold total
  simp_rw [he,ENNReal.tsum_eq_zero,mul_eq_zero,fun j => (positive hq j).ne',false_or,ENNReal.tsum_eq_zero]

theorem equivalent (h : Driver μ ν Y H) (hq : 0 < q) (hu : p < 1)
    (hf : Check f) (n : ℕ) (i : Phase) (x : X) :
    apply q p Y H ν f n i x = 0 ↔ total q μ f = 0 := by
  unfold apply
  rw [total_zero hq hf,lintegral_eq_zero_iff (h.test hf n i)]
  constructor
  · intro hh j k
    rw [←h.support _ (hf j k) x]
    apply (lintegral_eq_zero_iff ((hf j k).comp h.endp)).mpr
    exact hh.mono fun w hw => (sum_zero hq hu (h.pos w) n i (Y w)).mp hw j k
  intro hh
  have he (j k) : ∀ᵐ w ∂ν x, f j k (Y w) = 0 :=
    (lintegral_eq_zero_iff ((hf j k).comp h.endp)).mp
      ((h.support _ (hf j k) x).mpr (hh j k))
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (he j))] with w hw
  exact (sum_zero hq hu (h.pos w) n i (Y w)).mpr hw

theorem finite [IsFiniteMeasure μ] (hq : 0 ≤ q) (hb : ∀ j k x, f j k x ≤ 1) :
    total q μ f ≠ ⊤ := by
  have hh : total q μ f ≤ ∑' n, atom q n * (6 * μ Set.univ) := by
    refine ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left ?_ (zero_le _)
    rw [←lintegral_const]
    refine lintegral_mono fun x => ?_
    have he := ENNReal.tsum_le_tsum (fun i => hb n i x)
    simpa [tsum_fintype,Phase] using he
  rw [ENNReal.tsum_mul_right,mass hq,one_mul] at hh
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _)) hh

theorem additive {g : Test X} (hf : Check f) :
    total q μ (fun n i x => f n i x + g n i x) = total q μ f + total q μ g := by
  have hh (n : ℕ) := Measurable.ennreal_tsum (hf n)
  unfold total
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  simp_rw [ENNReal.tsum_add]
  rw [lintegral_add_left (hh n),mul_add]

end RenewableSelfRevision.WitnessAudit.Joint
