import RenewableSelfRevision.Predictor.Coins

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory
open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E A Y : Ω → Bool}

theorem correct_split (he : Measurable E) (ha : Measurable A) :
    μ.real {ω | A ω = E ω} =
      μ.real ((A ⁻¹' {true}) ∩ (E ⁻¹' {true})) +
      μ.real ((A ⁻¹' {false}) ∩ (E ⁻¹' {false})) := by
  have hh : {ω | A ω = E ω} = ((A ⁻¹' {true}) ∩ (E ⁻¹' {true})) ∪
      ((A ⁻¹' {false}) ∩ (E ⁻¹' {false})) := by
    ext ω
    cases h : A ω <;> cases k : E ω <;> simp [h,k]
  rw [hh]
  exact measureReal_union (disjoint_left.mpr fun ω h k => (show true ≠ false by decide)
    ((show A ω = true from h.1).symm.trans k.1))
    ((ha (measurableSet_singleton _)).inter (he (measurableSet_singleton _)))

theorem equiprobable (he : Measurable E) (ha : Measurable A)
    (hf : ∀ i, μ.real (E ⁻¹' {i}) = 1/2) (hi : IndepFun A E μ) :
    μ.real {ω | A ω = E ω} = 1/2 := by
  have hh (i : Bool) : μ.real ((A ⁻¹' {i}) ∩ (E ⁻¹' {i})) = μ.real (A ⁻¹' {i})*(1/2) := by
    rw [←hf i,measureReal_def,measureReal_def,measureReal_def,
      hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
        (measurableSet_singleton _),ENNReal.toReal_mul]
  have hc : A ⁻¹' {false} = (A ⁻¹' {true})ᶜ := by
    ext ω
    cases h : A ω <;> simp [h]
  rw [correct_split he ha,hh,hh,hc,measureReal_compl (ha (measurableSet_singleton _)),
    measureReal_univ_eq_one]
  ring

theorem fatal_choice {S : Set Ω} (he : Measurable E) (ha : Measurable A)
    (hf : ∀ i, μ.real (E ⁻¹' {i}) = 1/2) (hi : IndepFun A E μ)
    (hs : ∀ ω ∈ S, A ω = E ω) : μ.real S ≤ 1/2 :=
  (measureReal_mono (show S ⊆ {ω | A ω = E ω} from hs)).trans_eq (equiprobable he ha hf hi)

theorem rehearse {ε s q : ℝ} {S R : Set Ω}
    (he : Measurable E) (hy : Measurable Y)
    (hf : ∀ i, μ.real (E ⁻¹' {i}) = 1/2)
    (ht : ∀ i, μ.real ((Y ⁻¹' {i}) ∩ (E ⁻¹' {i})) =
      (1-ε)*μ.real (E ⁻¹' {i}))
    (hs : μ.real (S ∩ {ω | Y ω = E ω}) = s*μ.real {ω | Y ω = E ω})
    (hr : μ.real (R ∩ (S ∩ {ω | Y ω = E ω})) = q*μ.real (S ∩ {ω | Y ω = E ω})) :
    μ.real (R ∩ (S ∩ {ω | Y ω = E ω})) = s*q*(1-ε) := by
  rw [hr,hs,correct_split he hy,ht,ht,hf,hf]
  ring

theorem crossover {s q ε S Q : ℝ} :
    (1/2*S*Q < q*(s*(1-ε))) ↔ S*Q/2 < s*q*(1-ε) := by
  constructor <;> intro h <;> linarith

theorem window_mass {r h : ℝ} (hl : 0 < r) (hh : 0 ≤ h) (D τ ε q : ℝ) :
    (∫ t in (0:ℝ)..(D-τ), r * exp (-(r*t)) * exp (-(h*(t+τ))) * (1-ε) * q) =
      q*(1-ε)*exp (-(h*τ))*r/(r+h)*(1-exp (-((r+h)*(D-τ)))) := by
  have he (t : ℝ) : r * exp (-(r*t)) * exp (-(h*(t+τ))) * (1-ε) * q =
      q*(1-ε)*exp (-(h*τ)) * (r*exp (-((r+h)*t))) := by
    rw [mul_assoc r,←exp_add,show -(r*t)+ -(h*(t+τ)) = -(h*τ)+ -((r+h)*t) by ring,exp_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,←repair,repair_eq _ _ _ (by positivity)]
  ring

omit [IsProbabilityMeasure μ] in
theorem independent_comparison {A B C D : Set Ω} {h τ δ ε q : ℝ}
    (ha : μ.real A = exp (-h*τ)) (hb : μ.real B = 1-δ) (hc : μ.real C = 1-ε)
    (hd : μ.real D = q) (hi : IndepSet A B μ) (hj : IndepSet (A ∩ B) C μ)
    (hk : IndepSet ((A ∩ B) ∩ C) D μ) :
    μ.real (((A ∩ B) ∩ C) ∩ D) = exp (-h*τ)*(1-δ)*(1-ε)*q := by
  rw [←ha,←hb,←hc,←hd]
  simp only [measureReal_def,hk.measure_inter_eq_mul,hj.measure_inter_eq_mul,
    hi.measure_inter_eq_mul,ENNReal.toReal_mul]

end RenewableSelfRevision.Predictor

