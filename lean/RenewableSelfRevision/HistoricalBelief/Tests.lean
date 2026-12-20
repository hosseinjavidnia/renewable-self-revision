import RenewableSelfRevision.HistoricalBelief.Contrast
import RenewableSelfRevision.HistoricalBelief.Selection
import Mathlib.Probability.Independence.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal Classical

namespace Episode
theorem marks {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : I → Set Ω) (hm : ∀ i, MeasurableSet (E i))
    (h : iIndepSet (fun i => (E i)ᶜ) μ) (s : Finset I) :
    μ.real (⋂ i ∈ s,(E i)ᶜ) = ∏ i ∈ s,(1-μ.real (E i)) := by
  rw [measureReal_def,(iIndepSet_iff_meas_biInter (fun i => (hm i).compl)).mp h s,
    ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  exact (measureReal_compl (hm i)).trans (by rw [measureReal_univ_eq_one])

def waiting (u : ℝ) := ∑ i ∈ Finset.range 4,Predictor.poisson u i

theorem notPoisson {u : ℝ} (hu : 0 < u) : waiting (2*u) < waiting u ^ 2 := by
  have he (v : ℝ) : waiting v = exp (-v) * (1+v+v^2/2+v^3/6) := by
    norm_num [waiting,Predictor.poisson,Finset.sum_range_succ,Nat.factorial]
    ring
  rw [he,he,show -(2*u) = -u + -u by ring,exp_add,mul_pow (exp (-u)),←sq]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hc : 0 < 7/12*u^4+u^5/6+u^6/36 := by positivity
  linarith

end Episode

namespace Conflict

def twin (x : Bool) (_ : Unit) (a : Bool) : ℝ := if a=x then 9/10 else 6/10

def reverse (p : Bool → ℝ) := decide (p true < p false)

theorem reversal :
    (∀ x, reverse (twin x ()) = !x) ∧
    star twin (fun _ _ => 1/2) = 9/10 ∧
    pay twin (fun _ _ => 1/2) (fun x q => reverse (twin x q)) = 6/10 ∧
    (6/10:ℝ)-8/100 < 3/4 := by
  refine ⟨?_,?_,?_,by norm_num⟩
  · intro x
    cases x <;> norm_num [reverse,twin]
  · norm_num [star,better,twin,Fintype.sum_bool]
  norm_num [pay,reverse,twin,Fintype.sum_bool]

end Conflict

namespace Lottery

def dead (x : Bool) (B : Set (Option Bool)) : ℝ := if some x ∈ B then 1 else 0

def mixed (x : Bool) (B : Set (Option Bool)) : ℝ :=
  (if none ∈ B then 1/2 else 0) + dead x B / 2

theorem unobservable : mixed true ≠ mixed false ∧
    (∀ B,mixed true (B ∩ {none}) = mixed false (B ∩ {none})) := by
  constructor
  · intro h
    have := congrFun h {some true}
    norm_num [mixed,dead] at this
  intro B
  simp [mixed,dead]

theorem rationals {H Q : Type*} (p : H → Q → ℝ) (hp : ∀ x q,p x q ∈ Icc (0:ℝ) 1) :
    separates p (Ioo 0 1) := by
  intro x y q h
  obtain ⟨r,hu,hv⟩ := exists_rat_btwn h
  have hl := (hp x q).1.trans_lt hu
  have hh := hv.trans_le (hp y q).2
  exact ⟨r,⟨by exact_mod_cast hl,by exact_mod_cast hh⟩,hu,hv⟩

end Lottery
end RenewableSelfRevision.HistoricalBelief
