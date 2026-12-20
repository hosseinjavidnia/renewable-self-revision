import RenewableSelfRevision.HistoricalFamilyAudit.Tape

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal Classical

/-- Only the kept channel is allowed to continue. Unretained mass is
counted together with the other hazards. -/
structure Race (r d : ℝ) where
  active : ℝ
  other : ℝ
  selected : 0 < r
  loss : 0 < d
  enough : r ≤ active
  valid : 0 ≤ other
  ceiling : active-r+other ≤ d

namespace Race
variable {r d : ℝ} (p : Race r d)

def pad := d-(p.active-r+p.other)
def rate := p.active+p.other+p.pad

theorem charges : 0 ≤ p.pad ∧ p.rate=r+d ∧ r/p.active ∈ Set.Ioc (0:ℝ) 1 := by
  have ha := p.selected.trans_le p.enough
  exact ⟨sub_nonneg.mpr p.ceiling,by unfold rate pad; ring,
    div_pos p.selected ha,div_le_one_of_le₀ p.enough ha.le⟩

def wins :=
  ∫ u in Set.Ioi (0:ℝ),p.active * Real.exp (-p.rate*u) * (r/p.active)

theorem chance : p.wins=r/(r+d) := by
  have hr := p.selected
  have hd := p.loss
  have he : 0 < p.rate := by rw [p.charges.2.1]; positivity
  have ha := p.selected.trans_le p.enough
  unfold wins
  rw [integral_mul_const,integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr he),mul_zero,Real.exp_zero,p.charges.2.1]
  field_simp

theorem interior : p.wins ∈ Set.Ioo (0:ℝ) 1 := by
  rw [p.chance]
  have h := add_pos p.selected p.loss
  exact ⟨div_pos p.selected h,(div_lt_one h).mpr (lt_add_of_pos_right _ p.loss)⟩

end Race

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : ℝ}

/-- The qualification event Q is observed on the daughter's own future.
A is the independent auxiliary acceptance mark. D specifies a launch
stratum, including whether the parent later recharges. -/
structure Thin (μ : Measure Ω) (s : ℝ) (D Q A : Set Ω) (j : Ω → J) (p : J → ℝ) : Prop where
  hs : 0 < s
  lower : ∀ i,s ≤ p i
  upper : ∀ i,p i ≤ 1
  qualify : ∀ i,μ.real ((D ∩ {w | j w=i}) ∩ Q) = μ.real (D ∩ {w | j w=i}) * p i
  keep : ∀ i,μ.real (((D ∩ {w | j w=i}) ∩ Q) ∩ A) =
      μ.real ((D ∩ {w | j w=i}) ∩ Q) * (s/p i)

namespace Thin
variable {D Q A : Set Ω} {j : Ω → J} {p : J → ℝ} (h : Thin μ s D Q A j p)

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [IsProbabilityMeasure μ] in
include h in
theorem feasible (i : J) : s / p i ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨div_pos h.hs (h.hs.trans_le (h.lower i)),
    div_le_one_of_le₀ (h.lower i) (h.hs.trans_le (h.lower i)).le⟩

theorem split (hj : Measurable j) (hD : MeasurableSet D) :
    μ.real D = ∑ i, μ.real (D ∩ {w | j w=i}) := by
  have hd : Pairwise (Function.onFun Disjoint (fun i => D ∩ {w | j w=i})) := by
    intro i k hh
    exact Set.disjoint_left.mpr fun _ hi hk => hh (hi.2.symm.trans hk.2)
  have he : D = ⋃ i, D ∩ {w | j w=i} := by ext w; simp
  nth_rw 1 [he]
  exact measureReal_iUnion_fintype hd (fun i => hD.inter (hj (measurableSet_singleton i)))

include h in
theorem accepted (hj : Measurable j) (hD : MeasurableSet D)
    (hQ : MeasurableSet Q) (hA : MeasurableSet A) :
    μ.real (D ∩ (Q ∩ A)) = μ.real D * s := by
  rw [split hj (hD.inter (hQ.inter hA)),split hj hD,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [show (D ∩ (Q ∩ A)) ∩ {w | j w=i} =
      ((D ∩ {w | j w=i}) ∩ Q) ∩ A by ext; simp; tauto,h.keep,h.qualify]
  have hi := h.hs.trans_le (h.lower i)
  field_simp

end Thin

def kind (B R C : Set Ω) (w : Ω) : Fin 5 :=
  if w ∈ B then
    if w ∈ R then (if w ∈ C then 4 else 3) else (if w ∈ C then 2 else 1)
  else 0

theorem measurable_kind {B R C : Set Ω} (hB : MeasurableSet B)
    (hR : MeasurableSet R) (hC : MeasurableSet C) : Measurable (kind B R C) :=
  Measurable.ite hB (Measurable.ite hR (Measurable.ite hC measurable_const measurable_const)
    (Measurable.ite hC measurable_const measurable_const)) measurable_const

omit [MeasurableSpace Ω] in
theorem marks (B R Q A : Set Ω) (w : Ω) :
    (credit true (kind B R (Q ∩ A) w) ↔ w ∈ B ∧ w ∈ Q ∧ w ∈ A) ∧
    (credit false (kind B R (Q ∩ A) w) ↔ w ∈ B) ∧
    (restart (kind B R (Q ∩ A) w) ↔ w ∈ B ∧ w ∈ R) := by
  by_cases hb : w ∈ B <;> by_cases hr : w ∈ R <;> by_cases hq : w ∈ Q <;> by_cases ha : w ∈ A <;>
    simp +decide [kind,hb,hr,hq,ha,credit,restart]

end RenewableSelfRevision.HistoricalFamilyAudit
