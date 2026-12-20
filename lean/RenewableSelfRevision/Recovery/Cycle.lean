import RenewableSelfRevision.Recovery.Terms
import RenewableSelfRevision.Counting.Restart
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Cycle
open Outcome

/- Each state has its charged start, each sign its own fresh physical
input. Use a common source of random clocks to express equality of
future-relevant marks across different admissible register contents. -/
variable {S : Type} [Fintype S] [IsProbabilityMeasure μ]
structure Row (i : Plant) (μ : Measure Ω) (n : ℕ) (s b : Bool) where
  x : Ω → Path n
  orientation : ∀ w, (x w).sign = s
  changed : ∀ w, (x w).flip = xor s b
  rates : μ.real {ω | (x ω).raceWon} ∈ Icc i.ideal i.compulsory
  interrupted : μ.real {ω | (x ω).switched} ≤ 0.001
  costs : ∀ j, μ.real {ω | (x ω).raceWon ∧ trouble i (x ω) j} ≤ limit j

namespace Row
variable {s b : Bool} (T : Row i μ n s b)

def goal := verified i T.x
def served := {ω | point i (T.x ω)}
def detent (w : Ω) := (outcome i (T.x w)).installed

theorem limits : i.strong < μ.real T.goal ∧ μ.real T.goal ≤ μ.real T.served ∧
    μ.real T.served ≤ i.upper := attain T.x T.rates T.costs T.interrupted

omit [IsProbabilityMeasure μ] in
theorem sign {ω : Ω} (h : ω ∈ T.goal) : T.detent ω = b := by
  have he := (passes (show completed i (outcome i (T.x ω)) from h).1).2.2.2.1
  simp only [detent,outcome,he,T.orientation,T.changed]
  cases s <;> cases b <;>rfl

end Row

variable (T : ∀ s b, Row i μ n s b)
def cell (returning : Bool → Bool → Set Ω) (s b t : Bool) :=
  μ.real {ω | ω ∈ returning s b ∧ (T s b).detent ω = t}
def paid (returning : Bool → Bool → Set Ω) (s t : Bool) :=
  (cell T returning s false t + cell T returning s true t)/2

structure Closed (returning : Bool → Bool → Set Ω) : Prop where
  support : ∀ s b, (T s b).goal ⊆ returning s b
  service : ∀ s b, returning s b ⊆ (T s b).served
  measurable : ∀ s b t, MeasurableSet {ω | ω ∈ returning s b ∧ (T s b).detent ω = t}

variable {E : Bool → Bool → Set Ω}

theorem matched (h : Closed T E) (s b : Bool) : i.strong < cell T E s b b := by
  exact (T s b).limits.1.trans_le (measureReal_mono
    (fun ω hw => ⟨h.support s b hw,(T s b).sign hw⟩))

theorem split (h : Closed T E) (s b : Bool) : ∑ t, cell T E s b t = μ.real (E s b) := by
  let H := fun t => {ω | ω ∈ E s b ∧ (T s b).detent ω = t}
  have hh : Pairwise (Function.onFun Disjoint H) := by
    intro x y he
    exact Set.disjoint_left.mpr fun _ hx hy => he (hx.2.symm.trans hy.2)
  have he : (⋃ t, H t) = E s b := by ext ω;simp [H]
  exact (measureReal_iUnion_fintype (μ:=μ) hh (h.measurable s b)).symm.trans
    (congrArg μ.real he)

theorem covered (h : Closed T E) (s b : Bool) : i.strong < μ.real (E s b) ∧
    μ.real (E s b) ≤ i.upper :=
  ⟨(T s b).limits.1.trans_le (measureReal_mono (h.support s b)),
    (measureReal_mono (h.service s b)).trans (T s b).limits.2.2⟩

theorem regenerated (h : Closed T E) (s : Bool) :
    (∀ t, i.strong/2 ≤ paid T E s t) ∧
    ∑ t, paid T E s t ∈ Ioc i.strong i.upper := by
  constructor
  · intro t
    have hh := matched T h s t
    have hn (b t : Bool) : 0 ≤ cell T E s b t := measureReal_nonneg
    cases t <;> unfold paid <;> linarith [hn false true,hn true false]
  simp only [paid,←Finset.sum_div,Finset.sum_add_distrib,split T h]
  obtain ⟨h₁,h₂⟩ := covered T h s false
  obtain ⟨h₃,h₄⟩ := covered T h s true
  exact ⟨by linarith,by linarith⟩

end Cycle
end RenewableSelfRevision.Recovery
