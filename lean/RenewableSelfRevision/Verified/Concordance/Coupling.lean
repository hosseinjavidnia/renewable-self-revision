import RenewableSelfRevision.Ensemble.Information

/-! The two densities describe live receipts only. The coupling also
    records losses, represented by none. No common live mass is assumed. -/
noncomputable section
namespace RenewableSelfRevision.ProcessConcordance
open Set MeasureTheory

theorem live_disagreement {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure X}
    (u v : Ω → Option X) {a b : X → ℝ}
    (ha : Integrable a ν) (hb : Integrable b ν) (ma : Measurable a) (mb : Measurable b)
    (pa : ∀ s : Set X, MeasurableSet s → (∫ x in s, a x ∂ν) = μ.real (u ⁻¹' (some '' s)))
    (pb : ∀ s : Set X, MeasurableSet s → (∫ x in s, b x ∂ν) = μ.real (v ⁻¹' (some '' s))) :
    Ensemble.Information.tv ν a b ≤ μ.real {ω | u ω ≠ v ω} := by
  let E := {ω | u ω ≠ v ω}
  have bound (z y : Ω → Option X) (h : ∀ ω, ω ∉ E → z ω = y ω) (s : Set X) :
      μ.real (z ⁻¹' (some '' s)) - μ.real (y ⁻¹' (some '' s)) ≤ μ.real E := by
    have hs : z ⁻¹' (some '' s) ⊆ y ⁻¹' (some '' s) ∪ E := by
      intro w hw
      by_cases he : w ∈ E
      · exact .inr he
      left
      exact show y w ∈ some '' s from h w he ▸ (show z w ∈ some '' s from hw)
    exact sub_le_iff_le_add'.mpr ((measureReal_mono hs).trans (measureReal_union_le _ _))
  let S := {x | b x ≤ a x}
  have hs : MeasurableSet S := measurableSet_le mb ma
  have hp : (∫ x in S, |a x - b x| ∂ν) ≤ μ.real E := by
    have hi : (∫ x in S, |a x - b x| ∂ν) = ∫ x in S, a x - b x ∂ν :=
      setIntegral_congr_fun hs fun _ hx => abs_of_nonneg (sub_nonneg.mpr hx)
    rw [hi,integral_sub ha.integrableOn hb.integrableOn,pa _ hs,pb _ hs]
    exact bound u v (fun _ h => not_ne_iff.mp h) _
  have hn : (∫ x in Sᶜ, |a x - b x| ∂ν) ≤ μ.real E := by
    have hi : (∫ x in Sᶜ, |a x - b x| ∂ν) = ∫ x in Sᶜ, b x - a x ∂ν := by
      apply setIntegral_congr_fun hs.compl
      intro x hx
      change |a x - b x| = b x - a x
      change ¬ b x ≤ a x at hx
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
    rw [hi,integral_sub hb.integrableOn ha.integrableOn,pb _ hs.compl,pa _ hs.compl]
    exact bound v u (fun _ h => (not_ne_iff.mp h).symm) _
  unfold Ensemble.Information.tv
  rw [← integral_add_compl hs (show Integrable (fun x => |a x - b x|) ν from (ha.sub hb).abs)]
  change _ ≤ μ.real E
  linarith

end RenewableSelfRevision.ProcessConcordance
