import RenewableSelfRevision.Markov.Observations

/-!
Path invariance for a finite irreducible Markov edge process on any fixed
compact time interval. No mixing speed or nonsingular covariance is required.
-/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace Classical

variable {S A E : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {T : ℝ} [MeasurableSpace C(Time T,E)] [BorelSpace C(Time T,E)]
  (Q : Law S A) (o i : S) (M : S → A → E)

theorem row_invariance (hm : ∀ s, Q.row M s = 0) (hT : 0 ≤ T) :
    Tendsto (fun B : ℝ => Q.sequenceLaw (T := T) M i B) atTop
      (𝓝 (Q.limitLaw (T := T) M o)) := by
  let K := ∑ p : S × A, ‖M p.1 p.2‖
  have hK : 0 ≤ K := sum_nonneg fun _ _ => norm_nonneg _
  have hk (s a) : ‖M s a‖ ≤ K := single_le_sum
    (f := fun p : S × A => ‖M p.1 p.2‖) (fun _ _ => norm_nonneg _) (mem_univ (s,a))
  let μ := fun B : ℝ => Q.sequenceLaw (T := T) M i (max B 1)
  have he : ∀ᶠ B in atTop, μ B = Q.sequenceLaw (T := T) M i B := by
    filter_upwards [eventually_ge_atTop 1] with B hB
    simp only [μ,max_eq_left hB]
  have tight : IsTightMeasureSet (Set.range (fun B => (μ B : Measure C(Time T,E)))) := by
    refine Levy.tight_fourth_range μ hT (by positivity : 0 ≤ 288*K^4)
      (fun B => Q.initial_zero _ _ hT _) (fun B s t => ?_) (fun B s t => ?_)
    · exact Q.distribution_integrable _ _ _ _
    · exact Q.scaled_fourth hm hk hK i (by positivity) s t
  refine Tendsto.congr' he (Levy.weak_paths_of_char tight ?_)
  intro m u a
  refine (Q.phase_limit M o hm hT hK hk i u a).congr' ?_
  filter_upwards [he] with B hB
  rw [hB]

theorem corrected_invariance (Y : S → A → E) (hY : Q.center o (Q.row Y) = 0) (hT : 0 ≤ T) :
    Tendsto (fun B : ℝ => Q.sequenceLaw (T := T) (Q.correct o Y) i B) atTop
      (𝓝 (Q.limitLaw (T := T) (Q.correct o Y) o)) :=
  Q.row_invariance o i _ (Q.correct_centered o hY) hT

theorem corrected_sums (Y : S → A → E) (hY : Q.center o (Q.row Y) = 0) (hT : 0 ≤ T) :
    (∀ v, Q.admissible i v →
      Q.accumulated Y i v + Q.corrector o (Q.row Y) (Q.last i v) - Q.corrector o (Q.row Y) i ∈
        LinearMap.range (Q.scatter o (Q.correct o Y))) ∧
    (∀ z j v, Q.admissible j v → Q.last j v = j → 0 < ⟪Q.accumulated Y j v,z⟫_ℝ →
      0 < ⟪Q.scatter o (Q.correct o Y) z,z⟫_ℝ) ∧
    Tendsto (fun B : ℝ => Q.sequenceLaw (T := T) (Q.correct o Y) i B) atTop
      (𝓝 (Q.limitLaw (T := T) (Q.correct o Y) o)) :=
  ⟨fun _ h => Q.corrected_support o Y h,fun z _ _ h hc hp => Q.directional_positive o Y z h hc hp,
   Q.corrected_invariance o i Y hY hT⟩

end RenewableSelfRevision.Markov.Law
