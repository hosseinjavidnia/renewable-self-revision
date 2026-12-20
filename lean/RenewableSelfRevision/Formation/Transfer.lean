import RenewableSelfRevision.Formation.Races
import RenewableSelfRevision.Renewal.Kernels
import RenewableSelfRevision.Renewal.Inlet

open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Formation

inductive Plant | catalyst | exchange

namespace Plant

def lower : Plant → ℝ
  | catalyst => 0.79
  | exchange => 0.91

def strong : Plant → ℝ
  | catalyst => 0.794
  | exchange => 0.928

def upper : Plant → ℝ
  | catalyst => 0.820
  | exchange => 0.951

def locked : Plant → ℝ
  | catalyst => 0.779
  | exchange => 0.501

def ideal : Plant → ℝ
  | catalyst => race 50 * race 5 * 0.999
  | exchange => routing 1 * 0.998

def compulsory : Plant → ℝ
  | catalyst => race 50 * race 5
  | exchange => routing 1

def old : Plant → ℝ
  | catalyst => (race 50 * race 5 + race 50 * race 3)/2
  | exchange => (routing 1 + routing (-1))/2

theorem bounds (i : Plant) : 0 < i.lower ∧ i.lower < i.strong ∧
    i.strong < i.ideal - 0.02 ∧ i.compulsory + 0.001 ≤ i.upper ∧
    i.upper < 1 ∧ i.old + 0.001 ≤ i.locked := by
  obtain ⟨hl,hu,ho,_⟩ := paired
  cases i <;> norm_num [lower, strong, ideal, compulsory, upper, old, locked,
    lottery.1, lottery.2]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem numerical (i : Plant) : 0.995 * 0.995 * i.lower =
    (match i with | catalyst => 0.78211975 | exchange => 0.90092275) ∧
    i.locked < 0.995 * 0.995 * i.lower := by
  cases i <;> norm_num [lower,locked]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At one reached start and one prescribed relative draw, score the
potential matched service races before subtracting failures. The loss
events can be correlated with each other and with the potential race. -/
theorem conditional {J : Type*} [Fintype J] (i : Plant)
    (potential installed : Set Ω) (loss : J → Set Ω) (budget : J → ℝ)
    (h : potential ⊆ installed ∪ ⋃ j, loss j)
    (hideal : i.ideal ≤ μ.real potential)
    (hb : ∀ j, μ.real (loss j) ≤ budget j) (ht : ∑ j, budget j ≤ 0.02) :
    i.lower < μ.real installed ∧ i.strong < μ.real installed := by
  have he := (measureReal_mono (μ := μ) h).trans (measureReal_union_le _ _)
  have hl := (measureReal_iUnion_fintype_le (μ := μ) loss).trans
    ((Finset.sum_le_sum (fun j _ => hb j)).trans ht)
  have hh : i.strong < μ.real installed := by linarith [(bounds i).2.2.1]
  exact ⟨(bounds i).2.1.trans hh, hh⟩

theorem final_ceiling (i : Plant) (service raceWon interference : Set Ω)
    (h : service ⊆ raceWon ∪ interference)
    (hr : μ.real raceWon ≤ i.compulsory)
    (hi : μ.real interference ≤ 0.001) :
    μ.real service ≤ i.upper :=
  (measureReal_mono h).trans
    ((measureReal_union_le _ _).trans ((add_le_add hr hi).trans (bounds i).2.2.2.1))

variable {S : Type} [MeasurableSpace S]

theorem prescribed (i : Plant) (E : Set S) (hE : MeasurableSet E)
    (K : Bool → Kernel S S) (ν : Measure S) (signs : List Bool)
    (h : ∀ b, ∀ x ∈ E, ENNReal.ofReal i.lower ≤ K b x E) :
    ν E * (ENNReal.ofReal i.lower)^signs.length ≤
      Renewal.advance (signs.map K) ν E := by
  rw [mul_comm, ← List.length_map (f := K)]
  exact Renewal.advance_lower _ _ hE fun a ha => by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact h b

/-- Fair fresh sign and physical latch. K₁, K₀ here denote the two
conditional masses for restoring the installed class. -/
theorem powered (i : Plant) {K₀ K₁ A plus : ℝ} (h0 : i.lower ≤ K₀)
    (h1 : i.lower ≤ K₁) (ha : (K₀+K₁)/2 ≤ A) (hp : K₁/2 ≤ plus)
    (hu : A ≤ i.compulsory + 0.001) :
    i.lower ≤ A ∧ A ≤ i.upper ∧ i.lower/2 ≤ plus :=
  ⟨by linarith, hu.trans (bounds i).2.2.2.1, by linarith⟩

end Plant
end RenewableSelfRevision.Formation
