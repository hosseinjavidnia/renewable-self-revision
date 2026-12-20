import RenewableSelfRevision.Exchange.History

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open Ledger RenewableSelfRevision.Response.Matched RenewableSelfRevision.Kinetic RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal

def startCell (K : ℕ) (e a : Bool) (l : List Test) (stage : Bool) :=
  if stage then endState (due K) empty (setup K e) (some a)
  else endState (due K) empty (history K e l ++ returnTo K e) none

variable {S : Type*} [Fintype S] {e : Bool} {K : ℕ} {l : List Test}

structure Local (S : Type*) [Fintype S] where
  start : ℝ
  stop : ℝ
  order : start ≤ stop
  ν : Bool → Bool → Cell → S → ℝ
  isLaw : ∀ i j x, Law (ν i j x)
  Q : Bool → Bool → ℝ → Mat S
  cap : Bool → Bool → ℝ
  bd : ∀ i j, Bounded (Q i j) (cap i j)
  mark : Bool → Bool → Mat S
  deadline : ∀ i j, Stochastic (mark i j)

/-- Coordinates are local. Neither empty test sites nor pre-challenge charges
act on a fresh ready pair. The deterministic deadline may include failures. -/
def force (L : Local S) (K : ℕ) (e : Bool) (l : List Test) (a : Bool) : Arm S where
  start := L.start
  stop := L.stop
  initial s := L.ν e a (startCell K e a l s)
  law _ := L.isLaw e a _
  rate _ := L.Q e a
  cap _ := L.cap e a
  bound _ := L.bd e a
  jumps := .add L.order ⟨fun _ => L.mark e a, fun _ => L.deadline e a⟩ (.empty le_rfl)

theorem conditional_match (hK : 17 ≤ K) (e : Bool) (D : Test → Clocks) (l : List Test)
    (L : Local S) (a : Bool) :
    let A := force L K e l a
    A.initial true = A.initial false ∧ A.transition true = A.transition false ∧
    A.allowance = 0 ∧ ∀ v, A.signedMean v true = A.signedMean v false := by
  intro A
  have he : startCell K e a l true = startCell K e a l false :=
    (same_state hK e l D a).symm
  have hν : A.initial true = A.initial false := congrArg (L.ν e a) he
  have hj : synchronized A.jumps := ⟨rfl,trivial⟩
  have hQ : A.rate true = A.rate false := rfl
  have hh := A.jumps.comparison (A.bound true) (A.bound false)
  change ‖A.transition true-A.transition false‖ ≤ _ at hh
  simp [hQ,jump_cost hj] at hh
  rw [sub_eq_zero] at hh
  refine ⟨hν,hh,?_,?_⟩
  · simp [Arm.allowance,hν,tv,hQ,jump_cost hj]
  intro v
  rw [Arm.signedMean,Arm.signedMean,hν,hh]

theorem exactly_zero (hK : 17 ≤ K) (e : Bool) (D : Test → Clocks) (l : List Test)
    (L : Local S) (v : Fin 4 → S → ℝ) :
    let A := force L K e l
    budget A = 0 ∧ ∀ i, effect A (v i) true = effect A (v i) false := by
  intro A
  have hh (a) : (A a).allowance = 0 ∧ ∀ w,
      (A a).signedMean w true = (A a).signedMean w false :=
    (conditional_match hK e D l L a).2.2
  exact ⟨by simp [budget,(hh _).1],fun i => by simp only [effect,Arm.score,(hh _).2]⟩

theorem uncertain (A : Bool → Arm S) {models : Set (Bool → Arm S)} (hA : A ∈ models)
    (v : Fin 4 → S → ℝ) (hv : ∀ i z, v i z ∈ Icc (-1:ℝ) 1) (i : Fin 4) :
    |effect A (v i) true - effect A (v i) false| ≤ reachable models :=
  worst A hA (hv i)

end RenewableSelfRevision.Exchange

