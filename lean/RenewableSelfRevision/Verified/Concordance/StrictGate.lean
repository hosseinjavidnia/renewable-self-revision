import RenewableSelfRevision.HistoricalInformation.Masked

noncomputable section
namespace RenewableSelfRevision.Individual.Gate
open MeasureTheory Set HistoricalInformation
open scoped Classical
variable {X S O V : Type*} [MeasurableSpace X] [MeasurableSpace O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure X} [IsProbabilityMeasure μ] {v : ℝ}

/-- The manuscript uses U < v, whereas UniformField uses the closed CDF. -/
theorem mass {U : X → ℝ} (h : UniformField μ U) (hv : v ∈ Icc (0:ℝ) 1) :
    μ.real {x | U x < v} = v := by
  refine le_antisymm ?_ ?_
  · exact le_trans (b := μ.real {x | U x ≤ v}) (measureReal_mono (fun x (hx : U x < v) => hx.le)) (h.mass v hv).le
  by_contra! hh
  obtain ⟨t,ht,ht'⟩ := exists_between hh
  have he := h.mass t ⟨measureReal_nonneg.trans ht.le,ht'.le.trans hv.2⟩
  exact ht.not_ge (he.symm.le.trans (measureReal_mono (fun x (hx : U x ≤ t) => lt_of_le_of_lt hx ht')))

def gateBit (v u : ℝ) (r : Bool) := r && decide (u < v)

theorem lever {U : X → ℝ} (h : UniformField μ U) (hv : v ∈ Icc (0:ℝ) 1) :
    μ.real {x | gateBit v (U x) true} - μ.real {x | gateBit v (U x) false} = v := by
  simpa [gateBit] using mass h hv

def advanceAt (init : X → S) (step : ℕ → X → S → Bool → S)
    (read : ℕ → X → S → Bool) (U : ℕ → X → ℝ) (t : ℝ) (x : X) : ℕ → S
  | 0 => init x
  | i+1 =>
    let z := advanceAt init step read U t x i
    step i x z (gateBit t (U i x) (read i x z))

variable (init : X → S) (step : ℕ → X → S → Bool → S)
    (read : ℕ → X → S → Bool) (U : ℕ → X → ℝ)

omit [MeasurableSpace X] in
theorem agree (hv : 0 ≤ v) (x : X) (n : ℕ)
    (h : ∀ i < n, ¬ U i x < v) :
    advanceAt init step read U v x n = advanceAt init step read U 0 x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := h n (by omega)
    have hz : ¬ U n x < 0 := fun h' => hh (h'.trans_le hv)
    simp [advanceAt,ih (fun _ hi => h _ (by omega)),gateBit,hh,hz]

def out {Y : Type*} (F : X → S → Y) (t : ℝ) (n : ℕ) (x : X) :=
  F x (advanceAt init step read U t x n)

theorem comparison (h : ∀ i,UniformField μ (U i)) (hv : v ∈ Icc (0:ℝ) 1) (n : ℕ)
    (F : X → S → O) (f : X → S → V)
    (hF : Measurable (out init step read U F v n))
    (hG : Measurable (out init step read U F 0 n))
    (hf : Integrable (out init step read U f v n) μ)
    (hg : Integrable (out init step read U f 0 n) μ)
    {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ x, ‖out init step read U f v n x-out init step read U f 0 n x‖ ≤ B) :
    tv (μ.map (out init step read U F v n)) (μ.map (out init step read U F 0 n)) +
    ‖(∫ x,out init step read U f v n x ∂μ) - (∫ x,out init step read U f 0 n x ∂μ)‖ ≤
      n*((1+B)*v) := by
  let C := fun i : Fin n => {x | U i x < v}
  have hm (i : Fin n) : MeasurableSet (C i) :=
    measurableSet_lt (h i).measured measurable_const
  refine gate hb hF hG hf hg hd C hm (fun i => (mass (h i) hv).le) ?_
  intro x hx
  have hh : ∀ i < n, ¬ U i x < v :=
    fun i hi h' => hx (mem_iUnion.mpr ⟨⟨i,hi⟩,h'⟩)
  simp only [out,agree init step read U hv.1 x n hh,and_self]

end RenewableSelfRevision.Individual.Gate
