import RenewableSelfRevision.HistoricalInformation.Coin

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X S O V : Type*} [MeasurableSpace X] [MeasurableSpace O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {u v : ℝ} {n : ℕ}

structure UniformField (μ : Measure X) (U : X → ℝ) : Prop where
  measured : Measurable U
  mass : ∀ t ∈ Icc (0:ℝ) 1, μ.real {x | U x ≤ t} = t

theorem coin_band {U : X → ℝ} (h : UniformField μ U)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (he : u ≤ v) :
    μ.real {x | u < U x ∧ U x ≤ v} = v-u := by
  let A := {x | U x ≤ u}
  let B := {x | u < U x ∧ U x ≤ v}
  have hh : A ∪ B = {x | U x ≤ v} := by
    ext x; simp only [A,B,mem_union,mem_setOf_eq];constructor
    · exact fun h => h.elim (fun hx => hx.trans he) And.right
    · intro hx;exact (le_or_gt (U x) u).imp_right (fun h => ⟨h,hx⟩)
  have he' : Disjoint A B := Set.disjoint_left.mpr fun _ h h' => h'.1.not_ge h
  have hm : MeasurableSet B := (measurableSet_lt measurable_const h.measured).inter
    (measurableSet_le h.measured measurable_const)
  have hx := measureReal_union (μ:=μ) he' hm
  rw [hh,h.mass v hv,show μ.real A = u from h.mass u hu] at hx
  change μ.real B=v-u
  linarith

def arm (v t : ℝ) (r : Bool) : Bool := r && decide (t ≤ v)

omit [IsProbabilityMeasure μ] in
theorem lever {U : X → ℝ} (h : UniformField μ U)
    (hv : v ∈ Icc (0:ℝ) 1) :
    μ.real {x | arm v (U x) true} - μ.real {x | arm v (U x) false} = v := by
  simpa [arm] using h.mass v hv

def advance (init : X → S) (step : ℕ → X → S → Bool → S)
    (read : ℕ → X → S → Bool) (U : ℕ → X → ℝ) (t : ℝ) (x : X) : ℕ → S
  | 0 => init x
  | i+1 =>
    let z := advance init step read U t x i
    step i x z (arm t (U i x) (read i x z))

variable (init : X → S) (step : ℕ → X → S → Bool → S)
    (read : ℕ → X → S → Bool) (U : ℕ → X → ℝ)

omit [MeasurableSpace X] in
theorem no_band (he : u ≤ v) (x : X)
    (h : ∀ i < n, ¬(u < U i x ∧ U i x ≤ v)) :
    advance init step read U v x n = advance init step read U u x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : U n x ≤ v ↔ U n x ≤ u := by
      exact ⟨fun ht => le_of_not_gt fun h' => h n (by omega) ⟨h',ht⟩,fun ht => ht.trans he⟩
    simp [advance,ih (fun _ hi => h _ (by omega)),arm,hh]

def response {Y : Type*} (F : X → S → Y) (t : ℝ) (n : ℕ) (x : X) :=
  F x (advance init step read U t x n)

theorem multi (h : ∀ i,UniformField μ (U i)) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (he : u ≤ v) (n : ℕ)
    (F : X → S → O) (f : X → S → V)
    (hF : Measurable (response init step read U F v n))
    (hG : Measurable (response init step read U F u n))
    (hf : Integrable (response init step read U f v n) μ)
    (hg : Integrable (response init step read U f u n) μ)
    {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ x, ‖response init step read U f v n x-response init step read U f u n x‖ ≤ B) :
    tv (μ.map (response init step read U F v n)) (μ.map (response init step read U F u n)) +
    ‖(∫ x,response init step read U f v n x ∂μ) - (∫ x,response init step read U f u n x ∂μ)‖ ≤
      n*((1+B)*(v-u)) := by
  let C := fun i : Fin n => {x | u < U i x ∧ U i x ≤ v}
  have hm (i : Fin n) : MeasurableSet (C i) :=
    (measurableSet_lt measurable_const (h i).measured).inter
      (measurableSet_le (h i).measured measurable_const)
  refine gate hb hF hG hf hg hd C hm (fun i => (coin_band (h i) hu hv he).le) ?_
  intro x hx
  have hh : ∀ i < n,¬(u < U i x ∧ U i x ≤ v) :=
    fun i hi h' => hx (mem_iUnion.mpr ⟨⟨i,hi⟩,h'⟩)
  simp only [response,no_band init step read U he x hh,and_self]

end RenewableSelfRevision.HistoricalInformation
