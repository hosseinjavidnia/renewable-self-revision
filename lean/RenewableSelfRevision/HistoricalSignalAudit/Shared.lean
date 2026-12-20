import RenewableSelfRevision.HistoricalSignalAudit.Occupation
import Mathlib.MeasureTheory.Constructions.Projective

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Shared
open Set MeasureTheory Filter
open scoped ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

theorem projection {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    {P Q : Measure (∀ i,A i)} [IsFiniteMeasure P]
    (h : ∀ J : Finset ι, P.map J.restrict = Q.map J.restrict) : P=Q := by
  apply IsProjectiveLimit.unique (P:=fun J => P.map J.restrict)
  · intro J;rfl
  · intro J;exact (h J).symm

theorem adaptive {P Q : Measure (ℕ → Ω)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (next : ∀ n : ℕ, Measure (↥(Finset.Iic n) → Ω) → Measure (↥(Finset.Iic (n+1)) → Ω))
    (h0 : P.map (Finset.Iic (0:ℕ)).restrict = Q.map (Finset.Iic (0:ℕ)).restrict)
    (hp : ∀ n : ℕ,P.map (Finset.Iic (n+1)).restrict = next n (P.map (Finset.Iic n).restrict))
    (hq : ∀ n : ℕ,Q.map (Finset.Iic (n+1)).restrict = next n (Q.map (Finset.Iic n).restrict)) :
    P=Q := by
  have he (n : ℕ) : P.map (Finset.Iic n).restrict = Q.map (Finset.Iic n).restrict := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hp,hq,ih]
  apply projection
  intro J
  have h := J.subset_Iic_sup_id
  rw [←Finset.restrict₂_comp_restrict h,←Measure.map_map (Finset.measurable_restrict₂ h)
    (Finset.measurable_restrict _),he,Measure.map_map (Finset.measurable_restrict₂ h)
    (Finset.measurable_restrict _)]

theorem error [IsProbabilityMeasure μ] {A : Set Ω} (ha : MeasurableSet A)
    (h : μ=ν) : (μ.real A + ν.real Aᶜ)/2 = 1/2 := by
  rw [←h,measureReal_compl ha,measureReal_univ_eq_one]
  ring

theorem support [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hi : Integrable Y μ)
    {B : ℝ} (hb : 0 < B) (hy : ∀ᵐ w ∂μ,Y w ≤ B) :
    μ.real {w | Y w ≤ 0} ≤ 1 - (∫ w,Y w ∂μ)/B := by
  obtain ⟨f,hf,he⟩ := hi.1
  let A := {w | f w ≤ 0}
  have hm : MeasurableSet A := measurableSet_le hf.measurable measurable_const
  have ha : {w | Y w ≤ 0} =ᵐ[μ] A := by
    filter_upwards [he] with w hw
    change (Y w ≤ 0) = (f w ≤ 0)
    rw [hw]
  have hc : (∫ w,Y w ∂μ) ≤ μ.real Aᶜ * B := by
    rw [←smul_eq_mul,←integral_indicator_const B hm.compl]
    apply integral_mono_ae hi ((integrable_const B).indicator hm.compl)
    filter_upwards [he,hy] with w hw hu
    by_cases hw' : w ∈ A
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hw'),hw]
      exact hw'
    rw [indicator_of_mem (mem_compl hw')]
    exact hu
  rw [measureReal_compl hm,measureReal_univ_eq_one] at hc
  rw [measureReal_congr ha,le_sub_comm,div_le_iff₀ hb]
  exact hc

def response (a w : ℝ) : ℝ := if w=a then 0 else 2

theorem diagonal :
    (∀ a,∀ᵐ w ∂(volume.restrict (Icc (0:ℝ) 1)), response a w = 2) ∧
    (volume.restrict (Icc (0:ℝ) 1)).real {w | response w w ≤ 0}=1 := by
  constructor
  · intro a
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp [response]
  simp [response,Real.volume_real_Icc]

theorem stopped {T : Ω → ℝ≥0∞} (ht : Measurable T) {b W : ℝ} (hb : 0 < b)
    (h : ∀ n : ℕ,∃ z : ℝ, (∫⁻ w,min (T w) n ∂μ)=ENNReal.ofReal z ∧ 0 ≤ W-b*z) :
    (∫⁻ w,T w ∂μ) ≤ ENNReal.ofReal (W/b) ∧ ∀ᵐ w ∂μ,T w ≠ ⊤ := by
  let f (n : ℕ) (w : Ω) : ℝ≥0∞ := min (T w) n
  have he (w : Ω) : T w = ⨆ n, f n w := by
    change T w = ⨆ n : ℕ, T w ⊓ (n:ℝ≥0∞)
    rw [←inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  have hu : (∫⁻ w,T w ∂μ) ≤ ENNReal.ofReal (W/b) := by
    simp_rw [he]
    rw [lintegral_iSup (fun _ => ht.min measurable_const)
      (fun i j hij w => min_le_min le_rfl (Nat.cast_le.mpr hij))]
    apply iSup_le
    intro n
    obtain ⟨z,hz,hz'⟩ := h n
    rw [hz]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hb).mpr (by linarith))
  refine ⟨hu,?_⟩
  have hd := ae_lt_top ht (lt_of_le_of_lt hu ENNReal.ofReal_lt_top).ne
  exact hd.mono fun _ h' => h'.ne

end RenewableSelfRevision.HistoricalSignalAudit.Shared
