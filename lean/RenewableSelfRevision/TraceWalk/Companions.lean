import RenewableSelfRevision.TraceWalk.Guard

/-! Any finite family of negative-mean companions, with arbitrary
dependence on critical increments. Initial companion stores are full. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology Reserve
open scoped Classical
variable {S A E ι κ : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o s : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K : ℝ} {w : List A}
variable (R : κ → S → A → List ℝ) (P : List A → Prop)
  (hR : ∀ j, Q.center o (Q.row (Law.net (R j))) < 0)

def additional (B : ℝ) (w : List A) :=
  ∀ j, funded B B (Q.book (R j) s w)

include hR in
theorem add_companions (ht : 0 < T) {P : ℝ → List A → Prop} {r : ℝ}
    (h : Tendsto (fun B => Q.probability (horizon T B) s (P B)) atTop (𝓝 r)) :
    Tendsto (fun B => Q.probability (horizon T B) s
      (fun w => P B w ∧ additional Q s R B w)) atTop (𝓝 r) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    have hh := Q.covered_loss o R ht hR one_pos (sub_pos.mpr hb)
    filter_upwards [hh,h.eventually_const_lt hb',Q.checks_restore R,eventually_gt_atTop (0:ℝ)]
      with B hu hB hv hp
    let f := fun w => if P B w then (1:ℝ) else 0
    have hf (w) : 0 ≤ f w := by unfold f; split <;> simp
    have hk : Q.expect (horizon T B) s (fun w => f w ^ 2) ≤ 1 := by
      refine le_trans (b:=Q.expect (horizon T B) s (fun _ => (1:ℝ))) ?_ (Q.expect_const _ _ _).le
      exact Q.expect_mono fun _ _ => by unfold f; split <;> norm_num
    have hn : holds B (0:κ → ℝ) := fun _ => ⟨le_rfl,div_nonneg hp.le (by norm_num)⟩
    change b < Q.expect (horizon T B) s f at hB
    refine lt_of_lt_of_le (b:=Q.expect (horizon T B) s f - (b-a)) (by linarith) ?_
    apply (hu s f hf hk).trans
    apply Q.expect_mono
    intro w _
    by_cases hw : P B w
    · by_cases hc : Q.checks R B s w
      · have hz : additional Q s R B w := by
          intro j
          simpa using (hv B le_rfl s w hc 0 hn).1 j
        simp [f,hw,hc,hz]
      · simp [f,hw,hc]
        split <;> norm_num
    · simp [f,hw]
  · intro b hb
    filter_upwards [h.eventually_lt_const hb] with B hB
    exact lt_of_le_of_lt (Q.probability_mono fun _ _ hw => hw.1) hB

omit [Fintype S] [Fintype ι] in
theorem measurable_probability {P : (ι → ℝ) → List A → Prop} (n : ℕ)
    (hp : ∀ w, MeasurableSet {x | P x w}) :
    Measurable (fun x => Q.probability n s (P x)) := by
  simp only [probability,expect,smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun w _ =>
    measurable_const.mul (Measurable.ite (hp w) measurable_const measurable_const)

def total (G : Set (ι → ℝ)) (T B : ℝ) (P : (ι → ℝ) → List A → Prop) :=
  ∫ x in G, Q.probability (horizon T B) s (fun w => P x w ∧ additional Q s R B w)

include hR in
theorem total_limit (ht : 0 < T)
    {G : Set (ι → ℝ)} (hc : IsCompact G) {P : ℝ → (ι → ℝ) → List A → Prop}
    (hp : ∀ᶠ B in atTop, ∀ w, MeasurableSet {x | P B x w})
    {f : (ι → ℝ) → ℝ} (hl : ∀ᵐ x ∂volume.restrict G,
      Tendsto (fun B => Q.probability (horizon T B) s (P B x)) atTop (𝓝 (f x))) :
    Tendsto (fun B => total Q s R G T B (P B)) atTop (𝓝 (∫ x in G, f x)) := by
  haveI : IsFiniteMeasure (volume.restrict G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · filter_upwards [hp] with B hB
    apply Measurable.aestronglyMeasurable
    apply measurable_probability
    intro w
    by_cases h : additional Q s R B w <;> simp [h,hB]
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ =>
      (Real.norm_of_nonneg (probability_bounds ..).1).trans_le (probability_bounds ..).2
  · exact integrable_const _
  · filter_upwards [hl] with x hx
    exact add_companions Q o s R hR ht (P:=fun B => P B x) hx



end RenewableSelfRevision.TraceWalk
