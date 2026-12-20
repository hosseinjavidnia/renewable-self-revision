import RenewableSelfRevision.Recovery.Route
import RenewableSelfRevision.Ensemble.Branches
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Sleeve
open Outcome RenewableSelfRevision.Ensemble.Pilot
variable [IsProbabilityMeasure μ]

def minimum : Plant → ℝ
  | .catalyst => 0.40
  | .exchange => 0.49

omit [IsProbabilityMeasure μ] in
theorem passive {g k v s : ℝ} (hg : 0.995 ≤ g) (hc : 0.999 ≤ C)
    (hk : 0.999 ≤ k) (hv : 0 ≤ v)
    (hs : g*C*(k*race 50*race 5+v*race 50*race 3)/2-0.001 ≤ s) :
    minimum .catalyst ≤ s := by
  have hh : 0 ≤ v*race 50*race 3 := by
    have hl := paired.2.2.2.2
    exact mul_nonneg (mul_nonneg hv (by linarith)) (by linarith [(race_bounds (j:=3) (by norm_num)).1])
  have ht : 0.999*0.815 ≤ k*race 50*race 5+v*race 50*race 3 := by
    linarith [mul_le_mul hk paired.1.le (by norm_num) (by linarith)]
  have he := mul_le_mul hg hc (by norm_num) (by linarith)
  change 0.40 ≤ s
  linarith [mul_le_mul he ht (by norm_num) (by linarith)]

omit [IsProbabilityMeasure μ] in
theorem passiveX {g s : ℝ} (hg : 0.995 ≤ g) (hc : 0.998 ≤ C)
    (hs : g*C/2-0.001 ≤ s) :
    minimum .exchange ≤ s := by
  change 0.49 ≤ s
  linarith [mul_le_mul hg hc (by norm_num) (by linarith)]

def veto (k : ℕ) (p : Path n) :=
  {p with receipt := fun j => p.receipt j && decide (j.val ≠ k)}

def fallback (i : Plant) (p : Path n) :=
  point i p ∧ p.dispose ∧ p.regenerate ∧ p.refuel ∧
  ¬(outcome i p).newRecord ∧ ¬(outcome i p).validated

omit [IsProbabilityMeasure μ] in
theorem paid {p : Path n} (h : completed i (outcome i p)) (hb : p.flip)
    (k : ℕ) (hk : k < n) :
    fallback i (veto k p) ∧ (outcome i (veto k p)).installed = xor p.sign true ∧
    (outcome i (veto k p)).moved = mandatory i true := by
  obtain ⟨_,_,_,ha,hp,hc,hr,hu⟩ := changed h hb
  obtain ⟨_,_,_,ha',_,hm,_⟩ := passes h.1
  have he : ¬∀ j, (veto k p).receipt j := by
    intro ht
    simpa [veto] using ht ⟨k,hk⟩
  refine ⟨⟨hp,hc,hr,hu,no_receipt he ha⟩,?_,?_⟩
  · change xor p.sign (act i p) = _
    rw [ha']
    exact congrArg (xor p.sign) hb
  exact hm.trans (congrArg (mandatory i) hb)

theorem conditional_support {E S : Set Ω} {T : ℕ → Set Ω}
    (p : Ω → Path n) (fresh : ℕ → Set Ω)
    (potential : ∀ ω ∈ E, completed i (outcome i (p ω)) ∧ (p ω).flip)
    (hf : ∀ k < n, minimum i ≤ μ.real (fresh k))
    (hind : ∀ k < n, IndepSet (intact E T k \ T k) (fresh k) μ)
    (served : ∀ k < n, ∀ ω ∈ intact E T k \ T k, fallback i (veto k (p ω)) →
      ω ∈ fresh k → ω ∈ S) :
    ∀ k < n, minimum i * μ.real (intact E T k \ T k) ≤
      μ.real (S ∩ (intact E T k \ T k)) := by
  intro k hk
  let A := intact E T k \ T k
  have hh : A ∩ fresh k ⊆ S ∩ A := by
    intro ω hw
    obtain ⟨he,hb⟩ := potential ω (left E T k hw.1.1)
    exact ⟨served k hk ω hw.1 (paid he hb k hk).1 hw.2,hw.1⟩
  have he : μ.real (A ∩ fresh k) = μ.real A * μ.real (fresh k) := by
    simp only [Measure.real,(show μ (A ∩ fresh k) = _ from (hind k hk).measure_inter_eq_mul),
      ENNReal.toReal_mul]
    rfl
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_left (hf k hk) measureReal_nonneg).trans_eq he.symm).trans
    (measureReal_mono hh)

end Sleeve
end RenewableSelfRevision.Recovery
