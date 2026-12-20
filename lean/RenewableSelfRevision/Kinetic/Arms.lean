import RenewableSelfRevision.Kinetic.Payoff

noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

/-- Each arm separately has its own union of deterministic deadline times.
Within each arm true means stage and false means target. -/
structure Arm (S : Type*) [Fintype S] where
  start : ℝ
  stop : ℝ
  initial : Bool → S → ℝ
  law : ∀ i, Law (initial i)
  rate : Bool → ℝ → Mat S
  cap : Bool → ℝ
  bound : ∀ i, Bounded (rate i) (cap i)
  jumps : Jumps S start stop

variable {S : Type*} [Fintype S] {v : S → ℝ}

namespace Arm
variable (A : Arm S)

def transition (i : Bool) := A.jumps.apply (A.bound i) i
def signedMean (v : S → ℝ) (i : Bool) := payoff (A.initial i) (A.transition i) v
def score (v : S → ℝ) (i : Bool) := A.signedMean (unit v) i
def allowance := tv (A.initial true) (A.initial false) +
  (∫ x in A.start..A.stop, ‖A.rate true x - A.rate false x‖)/2 + A.jumps.debt/2

theorem markov (i : Bool) : Stochastic (A.transition i) := A.jumps.markov _ _

theorem range (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) (i : Bool) :
    A.score v i ∈ Icc (0:ℝ) 1 :=
  payoff_range (A.law i) (A.markov i).subkernel (unit_range hv)

theorem signedError (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) :
    |A.signedMean v true - A.signedMean v false| ≤ 2*A.allowance := by
  refine (signed (A.law true) (A.law false) (A.markov true) hv).trans ?_
  have h := A.jumps.comparison (A.bound true) (A.bound false)
  unfold allowance transition
  linarith

theorem error (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) :
    |A.score v true - A.score v false| ≤ A.allowance := by
  rw [score,score,signedMean,signedMean,unit_value (A.law _) (A.markov _),
    unit_value (A.law _) (A.markov _),←sub_div,add_sub_add_right_eq_sub,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := A.signedError hv
  unfold signedMean at he
  linarith

end Arm

variable (A : Bool → Arm S)

def effect (v : S → ℝ) (i : Bool) := (A true).score v i - (A false).score v i
def budget := min 2 ((A true).allowance + (A false).allowance)

theorem effect_range (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) (i : Bool) :
    effect A v i ∈ Icc (-1:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := (A true).range hv i
  obtain ⟨hl',hu'⟩ := (A false).range hv i
  rw [effect]
  constructor <;> linarith

theorem paired (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) :
    |effect A v true - effect A v false| ≤ budget A := by
  refine le_min ?_ ?_
  · obtain ⟨hl,hu⟩ := effect_range A hv true
    obtain ⟨hl',hu'⟩ := effect_range A hv false
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨hl,hu⟩ := abs_le.mp ((A true).error hv)
  obtain ⟨hl',hu'⟩ := abs_le.mp ((A false).error hv)
  rw [effect,effect,abs_le]
  constructor <;> linarith

def reachable (D : Set (Bool → Arm S)) := sSup (budget '' D)

theorem worst {D : Set (Bool → Arm S)} (hd : A ∈ D)
    (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) :
    |effect A v true - effect A v false| ≤ reachable D := by
  have hb : BddAbove (budget '' D) := ⟨2,by rintro _ ⟨z,_,rfl⟩; exact min_le_left _ _⟩
  exact (paired A hv).trans (le_csSup hb ⟨A,hd,rfl⟩)

theorem widen {D E : Set (Bool → Arm S)} (hd : D.Nonempty) (he : D ⊆ E) :
    reachable D ≤ reachable E := by
  have hb : BddAbove (budget '' E) := ⟨2,by rintro _ ⟨z,_,rfl⟩; exact min_le_left _ _⟩
  exact csSup_le_csSup hb (hd.image _) (Set.image_mono he)

theorem abstain {x r : ℝ} (hx : x ≤ 1) (hr : 0 ≤ r) :
    x-r-2 < 0 ∧ ¬((2:ℝ) ≤ 1) := by constructor <;> linarith

theorem intact :
    ((1:ℝ) - 0) - (1-1) = 1 ∧ |(1:ℝ)-1| < |(1-0)-(1-1)| := by norm_num

end RenewableSelfRevision.Kinetic
