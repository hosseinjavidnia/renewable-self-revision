import RenewableSelfRevision.HistoricalInformation.Forecast

noncomputable section
namespace RenewableSelfRevision.Individual.Scalar
open MeasureTheory HistoricalInformation
open scoped Classical

abbrev Action := ℕ → Bool
abbrev History := ℕ → Bool × Bool × Bool

/-- Sense, update and route. The two work units and the damaged integrity
unit are replaced at the end of each cycle. -/
def operate (budget integrity : ℕ) (sensor : Bool) (clamp : Option Bool) :=
  (budget-1-1+2, integrity-1+1, sensor, clamp.getD sensor)

theorem funded {b i : ℕ} (hb : 2 < b) (hi : 1 < i) (x : Bool) :
    0 < b-1-1 ∧ 0 < i-1 ∧ operate b i x none = (b,i,x,x) ∧
    operate b i x (some (!x)) = (b,i,x,!x) ∧
    (operate b i x none).2.2.2 ≠ (operate b i x (some (!x))).2.2.2 ∧
    (operate b i x none).2.2.1 ≠ (operate b i (!x) none).2.2.1 := by
  cases x <;> simp [operate] <;> omega

/-- A represented route sequence carries the actual chosen route,
the stable sensed bit, and an alive indicator at each time. -/
def law (x : Bool) (a : Action) : Measure History :=
  Measure.dirac (fun n => (x,a n,true))

theorem physical {b i : ℕ} (hb : 2 < b) (hi : 1 < i) (x : Bool) (a : Action) :
    (∀ n, operate b i x (some (a n)) = (b,i,x,a n)) ∧
    law x a = Measure.dirac (fun n =>
      let y := operate b i x (some (a n))
      (y.2.2.1, y.2.2.2, decide (0 < y.1 ∧ 0 < y.2.1))) := by
  have he (n) : operate b i x (some (a n)) = (b,i,x,a n) := by
    simp [operate]
    omega
  exact ⟨he,by simp [he, law,show 0 < b by omega,show 0 < i by omega]⟩

def alive (n : ℕ) : Set History := {w | (w n).2.2 = true}
def bit : Set History := {w | (w 0).1 = false}

def life (x : Bool) (H : ℕ) :=
  ⨆ a : Action, ∑ n ∈ Finset.range H, (law x a).real (alive n)

theorem survival (x : Bool) (a : Action) (n : ℕ) :
    (law x a).real (alive n) = 1 := by
  simp [measureReal_def,law,alive]

theorem lifetime (x : Bool) (H : ℕ) : life x H = H := by
  simp [life,survival]

theorem event (a : Action) :
    (law false a).real bit = 1 ∧ (law true a).real bit = 0 := by
  simp [law,measureReal_def,bit]

theorem distance : (⨆ a : Action, tv (law false a) (law true a)) = 1 := by
  have hb : MeasurableSet bit :=
    (measurable_pi_apply (X := fun _ : ℕ => Bool × Bool × Bool) 0).fst (measurableSet_singleton false)
  have he (a : Action) : tv (law false a) (law true a) = 1 := by
    unfold law
    exact separated hb (event a).1 (event a).2
  simp [he]

theorem obstruction (H : ℕ) (a : Action) :
    ¬ ∃ g : ℝ → ℝ, ∀ x, (law x a).real bit = g (life x H) := by
  rintro ⟨g,hg⟩
  have he := (event a).1.symm.trans (hg false)
  have he' := (event a).2.symm.trans (hg true)
  rw [lifetime] at he he'
  exact one_ne_zero (he.trans he'.symm)

end RenewableSelfRevision.Individual.Scalar
