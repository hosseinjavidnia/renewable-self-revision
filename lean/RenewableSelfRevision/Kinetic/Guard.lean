import RenewableSelfRevision.Kinetic.Barrier
import RenewableSelfRevision.Learning.Race

noncomputable section
namespace RenewableSelfRevision.Kinetic
open Learning Predictor Set Real Filter Topology MeasureTheory
open scoped NNReal Classical

variable {k h t d : ℝ} {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}

theorem killed_repair (hk : 0 < k) (hh : 0 ≤ h) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    let a : Bool → ℝ := fun i => if i then h else d
    ((Boundary.Clock.timer k).prod (Boundary.Clock.clocks a)).real (Boundary.Clock.first a t) =
      repair k (h+d) t := by
  dsimp only
  rw [Boundary.Clock.entrance hk (fun i => by split <;> assumption) ht,
    repair_eq _ _ _ (by positivity)]
  simp

/-- Dwell-time compensation for an actual first repair. There is one unit
jump at a successful arrival, none after damage or completion. -/
theorem first_repair (T : ObservedClock μ F) (τ : ℝ≥0)
    {A : Set Ω} (ha : MeasurableSet A) (Y : Ω → ℝ → ℝ)
    (hm : ∀ ω, T.M τ ω = A.indicator 1 ω)
    (hc : ∀ ω, T.C τ ω = ∫ s in (0:ℝ)..(τ:ℝ), k*Y ω s) :
    μ.real A = ∫ ω, (∫ s in (0:ℝ)..(τ:ℝ), k*Y ω s) ∂μ := by
  let R := fromDwell T
  have he := R.comp 0 τ (zero_le _) Set.univ MeasurableSet.univ
    (fun _ => 1) measurable_const ⟨1,by simp⟩
  simp only [R.M0,R.C0,setIntegral_univ,sub_zero,one_mul] at he
  have hi : Integrable (R.M τ) μ := by
    change Integrable (T.M τ) μ
    rw [show T.M τ = A.indicator 1 from funext hm]
    exact (integrable_const _).indicator ha
  have hj : Integrable (R.C τ) μ := by
    refine Integrable.of_bound ((R.ac τ).mono (F.le τ)).aestronglyMeasurable
      (R.K*τ) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg_C R _ _)]
    simpa [R.C0] using R.drift 0 τ (zero_le _) ω
  rw [integral_sub hi hj,sub_eq_zero] at he
  rw [←integral_indicator_one ha]
  simpa only [R,fromDwell,hm,hc] using he

theorem uncertain {l u kl ku h₀ h₁ : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (hk : 0 ≤ kl)
    (hp : 0 ≤ h₀) (hr : k ∈ Icc l u) (hm : d ∈ Icc kl ku) (hd : h ∈ Icc h₀ h₁) :
    repair (k*d) h t ∈ Icc (repair (l*kl) h₁ t) (repair (u*ku) h₀ t) :=
  envelope hl hk hp ht hr hm hd

omit [IsProbabilityMeasure μ] in
theorem joint_errors {A B C : Set Ω} {α η ζ : ℝ}
    (ha : μ.real A ≤ α) (hb : μ.real B ≤ η) (hc : μ.real C ≤ ζ) :
    μ.real (A ∪ B ∪ C) ≤ α+η+ζ :=
  (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add ha hb)) hc)

end RenewableSelfRevision.Kinetic
