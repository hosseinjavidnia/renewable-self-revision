import RenewableSelfRevision.TraceWalk.Moving

/-! Strip limits for any sequence of finite physical observations squeezed
between the path tests with a vanishing margin. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {S A E ι α : Type*} [Fintype S] [Fintype A] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o s : S) (M : S → A → E) (X : E →L[ℝ] (ι → ℝ))
  {G : Set (ι → ℝ)} {T : ℝ} (t : Time T) (i : ι) {x v : ι → ℝ} {γ ε : ℝ}
  {l : Filter α} [l.IsCountablyGenerated] {B δ : α → ℝ}

def liftOp (X : E →L[ℝ] (ι → ℝ)) (J : Set (ℝ × C(Time T,ι → ℝ))) :=
  (fun z : ℝ × C(Time T,E) => (z.1,Wiener.project X T z.2)) ⁻¹' J

omit [Fintype S] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem law_event (b d : ℝ) (J : Set (ℝ × C(Time T,ι → ℝ))) (hj : MeasurableSet J) :
    (((Q.sequenceLaw M s b : ProbabilityMeasure C(Time T,E)) : Measure C(Time T,E))).real
      {w | (d,w) ∈ liftOp X J} = Q.probability (horizon T b) s
      (fun w => (d,Wiener.project X T (Q.scaledPath M s T b w)) ∈ J) := by
  have ha : MeasurableSet {w | (d,w) ∈ liftOp X J} :=
    hj.preimage (measurable_const.prodMk (Wiener.project_continuous X T).measurable)
  rw [← setIntegral_one_eq_measureReal,← integral_indicator ha,sequenceLaw,distribution_integral]
  unfold probability
  apply Q.expect_congr
  intro w _ _
  simp [Set.indicator,liftOp]

theorem limit_event (J : Set (ℝ × C(Time T,ι → ℝ))) (hj : MeasurableSet J) :
    (((Q.limitLaw M o : ProbabilityMeasure C(Time T,E)) : Measure C(Time T,E))).real
      {w | (0,w) ∈ liftOp X J} =
    (Wiener.window (X.comp (Q.driver o M)) T).real {w | (0,w) ∈ J} := by
  have ha : MeasurableSet {w | (0,w) ∈ J} :=
    hj.preimage (measurable_const.prodMk measurable_id)
  rw [← Wiener.project_window,Measure.real,Measure.real,
    Measure.map_apply (Wiener.project_continuous _ _).measurable ha]
  rfl

def Tested (P : α → List A → Prop) (δ B : α → ℝ)
    (x : ι → ℝ) (G : Set (ι → ℝ)) (ε : ℝ) (l : Filter α) : Prop :=
  ∀ᶠ n in l, ∀ w : List A, w.length = horizon T (B n) →
    let y := Wiener.project X T (Q.scaledPath M s T (B n) w)
    ((δ n,y) ∈ innerStrip G x t i ε → P n w) ∧ (P n w → (δ n,y) ∈ outerStrip G x t i ε)

theorem sample_limit (hM : ∀ s, Q.row M s = 0)
    (hv : ∀ i, 0 < v i) (hD : Diagonal v (X.comp (Q.driver o M)))
    (hg : Joint.Geometry G γ) (hx : 0 ≤ x) (hi : Room G x)
    (ht : 0 < t.val) (he : 0 < ε) (hb : Tendsto B l atTop) (hd : Tendsto δ l (𝓝 0))
    {P : α → List A → Prop} (hp : Tested Q s M X t i P δ B x G ε l) :
    Tendsto (fun n => Q.probability (horizon T (B n)) s (P n)) l
      (𝓝 ((Wiener.window (X.comp (Q.driver o M)) T).real (strip G x t i ε))) := by
  have hμ := (Q.row_invariance o s M hM (ht.le.trans t.property.2)).comp hb
  have ha := strip_ae _ v t i he ht hg hD hv hx hi
  have hc : Continuous (fun z : ℝ × C(Time T,E) => (z.1,Wiener.project X T z.2)) :=
    continuous_fst.prodMk ((Wiener.project_continuous X T).comp continuous_snd)
  apply tendsto_order.mpr
  constructor
  · intro c h
    have hu := innerStrip_open (x:=x) (ε:=ε) t i hg
    have hu' : IsOpen (liftOp X (innerStrip G x t i ε)) := hu.preimage hc
    have hh := moving_lower hμ hd hu' (c:=c) (by
      rw [limit_event Q o M X _ hu.measurableSet]
      exact h.trans_eq (measureReal_congr (ha.mono fun _ h => propext h.1.symm)))
    filter_upwards [hh,hp] with n hn hn'
    change c < (Q.sequenceLaw (T:=T) M s (B n) : Measure C(Time T,E)).real _ at hn
    rw [law_event Q s M X _ _ _ hu.measurableSet] at hn
    exact hn.trans_le (Q.probability_mono fun w hw => (hn' w hw).1)
  · intro c h
    have hu := outerStrip_closed (G:=G) (x:=x) (ε:=ε) t i
    have hu' : IsClosed (liftOp X (outerStrip G x t i ε)) := hu.preimage hc
    have hh := moving_upper hμ hd hu' (c:=c) (by
      rw [limit_event Q o M X _ hu.measurableSet]
      exact lt_of_eq_of_lt (measureReal_congr (ha.mono fun _ h => propext h.2)) h)
    filter_upwards [hh,hp] with n hn hn'
    change (Q.sequenceLaw (T:=T) M s (B n) : Measure C(Time T,E)).real _ < c at hn
    rw [law_event Q s M X _ _ _ hu.measurableSet] at hn
    exact lt_of_le_of_lt (Q.probability_mono fun w hw => (hn' w hw).2) hn



end RenewableSelfRevision.TraceWalk
