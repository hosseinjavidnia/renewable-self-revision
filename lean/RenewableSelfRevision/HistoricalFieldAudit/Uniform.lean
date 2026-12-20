import RenewableSelfRevision.HistoricalFieldAudit.Corridor
import RenewableSelfRevision.HistoricalDynamics.FieldBounds

/-! A single high-probability event works for every feedback schedule. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open ProbabilityTheory MeasureTheory
open scoped NNReal
open HistoricalDynamics.Fields

variable {ι : Type*} [Fintype ι] (m : ι → Mode) (T : ℝ≥0)

def width (J : ℕ) (T : ℝ≥0) : ℝ := √(2*T*Real.log (8*J))

def safe : Set (Wiener.Sample ι) :=
  {ω | ∀ i, ∀ s ≤ T, |(m i).Z s (ω i)| ≤ (m i).σ * width (Fintype.card ι) T}

theorem safe_eq : (safe m T)ᶜ = ⋃ i ∈ Finset.univ, Function.eval i ⁻¹'
    (m i).bad T ((m i).σ * width (Fintype.card ι) T) := by
  ext ω
  simp [safe,Mode.bad,Function.eval]

theorem safe_meas : MeasurableSet (safe m T) := by
  rw [← MeasurableSet.compl_iff,safe_eq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (measurable_pi_apply i) ((m i).bad_meas ..)

theorem safety [Nonempty ι] (hT : 0 < T) : 3/4 ≤ (Wiener.base ι).real (safe m T) := by
  let b := width (Fintype.card ι) T
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hJ : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α:=ι)
  have he := corridor (b:=b) (show (0:ℝ) < T from hT) hJ rfl
  rw [neg_div] at he
  have hu : (Wiener.base ι).real (safe m T)ᶜ ≤ 1/4 := by
    rw [safe_eq,← he]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h (i : ι) : (Wiener.base ι).real
        (Function.eval i ⁻¹' (m i).bad T ((m i).σ * b)) ≤ 2 * Real.exp (-(b^2/(2*T))) := by
      have hμ : MeasurePreserving (Function.eval i) (Wiener.base ι) gaussianLimit :=
        measurePreserving_eval (fun _ : ι => gaussianLimit) i
      rw [measureReal_def,← Measure.map_apply hμ.measurable ((m i).bad_meas ..),hμ.map_eq]
      exact (m i).maximal hb hT
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [measureReal_compl (safe_meas m T),measureReal_univ_eq_one] at hu
  linarith

theorem signal {ω : Wiener.Sample ι} (hw : ω ∈ safe m T) {s : ℝ≥0} (hs : s ≤ T)
    {K : ℝ} (hK : 0 < K) {w z : ℝ} (hwz : w ≤ z)
    (φ b M C : ι → ℝ) (hφ : ∀ i, |φ i| ≤ M i) (hb : ∀ i, |b i| ≤ C i) :
    ligand K (w - ∑ i, M i * (C i + (m i).σ * width (Fintype.card ι) T)) ≤
      ligand K (z + ∑ i, φ i * (b i + (m i).Z s (ω i))) := by
  apply (strict hK).monotone
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  refine add_le_add hwz (Finset.sum_le_sum fun i _ => ?_)
  apply neg_le.mp
  apply (neg_le_abs _).trans
  rw [abs_mul]
  exact mul_le_mul (hφ i) ((abs_add_le ..).trans (add_le_add (hb i) (hw i s hs)))
    (abs_nonneg _) ((abs_nonneg _).trans (hφ i))

end RenewableSelfRevision.HistoricalFieldAudit
