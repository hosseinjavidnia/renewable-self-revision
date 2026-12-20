import RenewableSelfRevision.TraceWalk.Reference

/-! Literal product law of the uniform preparation and the finite word,
conditioned on paid survival. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology Reserve
open scoped Classical
variable {S A E ι κ : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o s : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K : ℝ} {w : List A}
variable [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]
  (R : κ → S → A → List ℝ)
  {G : Set (ι → ℝ)} {γ ε : ℝ} (hg : Joint.Geometry G γ)
  (ht : 0 < T) (i : ι) (P : (ι → ℝ) → List A → Prop)
  (hp : ∀ w, MeasurableSet {x | P x w})

def finiteLaw (G : Set (ι → ℝ)) (n : ℕ) :=
  (uniform G).prod (Q.distribution n s id : Measure (List A))

def keep (B : ℝ) (P : (ι → ℝ) → List A → Prop) :=
  {p : (ι → ℝ) × List A | P p.1 p.2 ∧ additional Q s R B p.2}

def witness (t : Time T) (i : ι) (ε B : ℝ) :=
  {p : (ι → ℝ) × List A | inspect Q s L t i p.1 ε B p.2}

omit [Fintype S] [Fintype ι] in
theorem rectangle_meas (hp : ∀ w, MeasurableSet {x | P x w}) :
    MeasurableSet {p : (ι → ℝ) × List A | P p.1 p.2} := by
  have he : {p : (ι → ℝ) × List A | P p.1 p.2} =
      ⋃ w, {x | P x w} ×ˢ ({w} : Set (List A)) := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion fun w => (hp w).prod (measurableSet_singleton _)

include hp in
omit [Fintype S] [Fintype ι] [Fintype κ] in
theorem keep_meas : MeasurableSet (keep Q s R B P) := by
  apply rectangle_meas (P:=fun x w => P x w ∧ additional Q s R B w)
  intro w
  by_cases h : additional Q s R B w <;> simp [h,hp]

omit [Fintype S] in
theorem witness_meas : MeasurableSet (witness Q s L (mid ht) i ε B) :=
  rectangle_meas (fun x w => inspect Q s L (mid ht) i x ε B w)
    (inspect_measurable Q s L _ i ε)

omit [Fintype S] [Fintype κ] in
theorem keep_real (hp : ∀ w, MeasurableSet {x | P x w}) :
    (finiteLaw Q s G (horizon T B)).real (keep Q s R B P) =
      (volume.real G)⁻¹ * total Q s R G T B P := by
  rw [finiteLaw,prod_real _ _ _ (keep_meas Q s R P hp),uniform,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,total]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hm : MeasurableSet (Prod.mk x ⁻¹' keep Q s R B P) := (keep_meas Q s R (B:=B) P hp).preimage (measurable_const (a:=x) |>.prodMk measurable_id)
  rw [← setIntegral_one_eq_measureReal,← integral_indicator hm,distribution_integral,probability]
  apply Law.expect_congr
  intro w _ _
  simp [Set.indicator,keep]

def conditional (G : Set (ι → ℝ)) (ht : 0 < T) (i : ι) (ε B : ℝ)
    (P : (ι → ℝ) → List A → Prop) :=
  (ProbabilityTheory.cond (finiteLaw Q s G (horizon (T+T) B)) (keep Q s R B P)).real
    (witness Q s L (mid ht) i ε B)

include hg hp in
omit [Fintype S] [Fintype κ] in
theorem conditional_eq :
    conditional Q s L R G ht i ε B P = experiment Q s L R G ht i ε B P := by
  let J := fun x w => P x w ∧ inspect Q s L (mid ht) i x ε B w
  have hh : keep Q s R B P ∩ witness Q s L (mid ht) i ε B = keep Q s R B J := by
    ext z; simp [keep,witness,J,and_assoc,and_left_comm,and_comm]
  have hm (w) : MeasurableSet {x | J x w} :=
    (hp w).inter (inspect_measurable Q s L (mid ht) i ε w)
  rw [conditional,Measure.real,ProbabilityTheory.cond_apply (keep_meas Q s R P hp),
    hh,ENNReal.toReal_mul,ENNReal.toReal_inv,← measureReal_def,← measureReal_def,
    keep_real Q s R P hp,keep_real Q s R J hm,← div_eq_inv_mul,mul_div_mul_left]
  · rfl
  · exact inv_ne_zero (ENNReal.toReal_pos (volume_pos hg).ne' hg.compact.measure_lt_top.ne).ne'



end RenewableSelfRevision.TraceWalk
