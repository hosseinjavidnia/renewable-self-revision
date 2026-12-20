import RenewableSelfRevision.Perron.Mass
import RenewableSelfRevision.Upper.Rates
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A finite-state construction for a zero centered current. Infima
attained only at unbounded prices are included. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] (M : Block S A)
  (Y : S → A → ℝ) (o : S) {ε s r m C : ℝ} {w : List A}

theorem tilted_near (hm : ∀ t, m ≤ M.pressure Y t) (he : 0 < ε) :
    ∃ t, |(M.tilt Y t).localMean Y o| < ε ∧ t * (M.tilt Y t).localMean Y o ≤ 0 := by
  let a := ε^2 / (8*(M.pressure Y 0 - m + 1))
  have h := sub_nonneg.mpr (hm 0)
  have ha : 0 < a := by unfold a; positivity
  have heq : a*(8*(M.pressure Y 0 - m + 1)) = ε^2 :=
    div_mul_cancel₀ _ (by positivity)
  let f := fun t => M.pressure Y t + a*t^2
  let d := (M.pressure Y 0 - m)/a+1
  have hd : 1 ≤ d := le_add_of_nonneg_left (div_nonneg h ha.le)
  have h0 : (0:ℝ) ∈ Set.Icc (-d) d := ⟨by linarith, by linarith⟩
  have hc : Continuous f := (M.pressure_continuous Y).add (continuous_const.mul (continuous_id.pow 2))
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn ⟨_,h0⟩ hc.continuousOn
  have ht0 : f t ≤ f 0 := ht h0
  have hu : IsMinOn f Set.univ t := by
    intro x _
    by_cases hx : x ∈ Set.Icc (-d) d
    · exact ht hx
    refine ht0.trans ?_
    have hu : d < |x| := lt_of_not_ge (fun hu => hx (abs_le.mp hu))
    have hx' : d ≤ x^2 := by nlinarith [sq_abs x]
    have hs : M.pressure Y 0 - m ≤ x^2*a := (div_le_iff₀ ha).mp (by unfold d at hx'; linarith)
    unfold f
    linarith [hm x]
  have hw : HasDerivAt f ((M.tilt Y t).localMean Y o+a*(2*t)) t := by
    simpa [f] using (M.pressure_regular Y o t).2.add (((hasDerivAt_id' t).pow 2).const_mul a)
  have hz := (hu.isLocalMin (Filter.univ_mem)).hasDerivAt_eq_zero hw
  have hc' : (M.tilt Y t).localMean Y o = -(a*(2*t)) := eq_neg_of_add_eq_zero_left hz
  refine ⟨t,?_,?_⟩
  · have hb : a*t^2 ≤ M.pressure Y 0 - m := by unfold f at ht0; linarith [hm t]
    rw [hc']
    nlinarith only [sq_abs (-(a*(2*t))),heq,ha,mul_le_mul_of_nonneg_left hb ha.le,
      mul_nonneg ha.le h,he,abs_nonneg (-(a*(2*t)))]
  · rw [hc']
    nlinarith only [mul_nonneg ha.le (sq_nonneg t)]

end RenewableSelfRevision.Stroke
