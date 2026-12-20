import RenewableSelfRevision.HistoricalBelief.Sampler

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Construction
open MeasureTheory ProbabilityTheory Set Sampler
open scoped ENNReal Classical

abbrev Root (S A O : Type*) := Option (List (A × O) × S)
abbrev Response (S O : Type*) := (O × S) ⊕ Bool
abbrev Outcome (S A O : Type*) := S ⊕ (A × Response S O)
abbrev Tape (S A O : Type*) := Root S A O → Outcome S A O

variable {S A O : Type*} [Fintype S] [Fintype O] [Fintype A]
    (D : Camera S A O) (π : Policy A O) (b : Belief S) (J : A → S → ℝ)

def chance (a : A) (i : S) : Response S O → ℝ
  | .inl (o,j) => D.K a o i j
  | .inr true => J a i
  | .inr false => D.loss J a i

def weight : Root S A O → Outcome S A O → ℝ
  | none,.inl i => b.val i
  | some (h,i),.inr (a,s) => π.k h a * chance D J a i s
  | _,_ => 0

def legal := (∀ a i, 0 ≤ J a i) ∧ (∀ a i,0 ≤ D.loss J a i)

omit [Fintype A] in
theorem normalized (h : legal D J) (a : A) (i : S) : Predictor.Law (chance D J a i) := by
  constructor
  · rintro (⟨o,j⟩|u)
    · exact D.pos _ _ _ _
    cases u
    · exact h.2 _ _
    exact h.1 _ _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [chance,Camera.loss]
  ring

theorem prob (h : legal D J) (z : Root S A O) : Predictor.Law (weight D π b J z) := by
  obtain _|⟨w,i⟩ := z
  · constructor
    · rintro (j|_)
      · exact b.property.nn _
      exact le_rfl
    simp [Fintype.sum_sum_type,weight,b.property.sum]
  constructor
  · rintro (j|⟨a,s⟩)
    · exact le_rfl
    exact mul_nonneg ((π.law _).nn _) ((normalized D J h a i).nn s)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [weight,Finset.sum_const_zero,zero_add,←Finset.mul_sum,
    fun a => (normalized D J h a i).sum,mul_one,(π.law w).sum]

variable [MeasurableSpace (Outcome S A O)] [MeasurableSingletonClass (Outcome S A O)]

def coin (h : legal D J) (z : Root S A O) := (law _ (prob D π b J h z)).toMeasure

instance isLaw (h : legal D J) (z : Root S A O) : IsProbabilityMeasure (coin D π b J h z) := by
  unfold coin
  infer_instance

def path (h : legal D J) : Measure (Tape S A O) := Measure.infinitePi (coin D π b J h)

instance isPath (h : legal D J) : IsProbabilityMeasure (path D π b J h) := by
  unfold path
  infer_instance

theorem cost (h : legal D J) (i : Root S A O) (x : Outcome S A O)
    {E : Set (Tape S A O)} {R : Set (Root S A O)} (hf : i ∉ R)
    (he : MeasurableSet[prior (Outcome S A O) R] E) :
    (path D π b J h).real (E ∩ draw i x) =
    (path D π b J h).real E * weight D π b J i x := by
  rw [path,fresh _ i _ hf he]
  exact congrArg (_ * ·) (point _ (prob D π b J h i) x)

end RenewableSelfRevision.HistoricalBelief.Construction
