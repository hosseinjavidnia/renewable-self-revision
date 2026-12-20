import RenewableSelfRevision.Recovery.Axis
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)
open Guard
open Guard Outcome

def allReport (s y v : Bool) (x : d.Ω) : Path n :=
  {d.nominal v s x with signal := some y}

def rivals (y w p v : Bool) := if v = y then
    {x | d.endpoint v w p x} ∪ d.incident v else univ

theorem extreme (s y w p : Bool) :
    d.Allowed s (d.allReport s y) y w p (d.rivals y w p) := by
  intro x hx hn
  have hh := hx.2
  rw [rivals,if_pos rfl] at hh
  exact hh.resolve_right hn

variable {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (proj : Bool → Z → d.Ω) (s y : Bool)

structure Observation (L : Bool → Set Z) : Prop where
  marginal : ∀ v B, ν.real ((proj v) ⁻¹' B) = d.μ.real B
  strobe : ∀ v z, d.ok v quiet (proj v z) → (z ∈ L v ↔ (d.nominal v s (proj v z)).signal = some y)

variable {L : Bool → Set Z}

omit [IsProbabilityMeasure ν] in theorem contains (h : d.Observation ν proj s y L) (v : Bool) :
    L v ⊆ proj v ⁻¹' d.cell s (d.allReport s y) v y := by
  intro z hz
  change (d.actual v s (d.allReport s y v) (proj v z)).signal = some y
  rw [actual]
  split
  · exact (h.strobe v z ‹_›).mp hz
  rfl

omit [IsProbabilityMeasure ν] in theorem lower_projection (h : d.Observation ν proj s y L) :
    proj y ⁻¹' (d.goal s (d.allReport s y) y) ⊆ L y := by
  intro z hz
  have hw : d.ok y quiet (proj y z) := by
    have hu := hz.1.1
    cases hh : d.ok y quiet (proj y z)
    · simp [outcome,run,actual,hh] at hu
    rfl
  have he := (d.paid y s (d.allReport s y)).2 hz
  change (d.actual y s (d.allReport s y y) (proj y z)).signal = some y at he
  rw [actual,if_pos hw] at he
  exact (h.strobe y z hw).mpr he

theorem denominator_bounds (h : d.Observation ν proj s y L) :
    0 < ν.real (L y) + ν.real (L (!y)) ∧
    ν.real (L y) + ν.real (L (!y)) ≤ d.denominator s (d.allReport s y) y := by
  have hb (v : Bool) : ν.real (L v) ≤ d.μ.real (d.cell s (d.allReport s y) v y) :=
    (measureReal_mono (d.contains ν proj s y h v)).trans_eq (h.marginal _ _)
  have he := measureReal_mono (μ:=ν) (d.lower_projection ν proj s y h)
  rw [h.marginal] at he
  have ht := (d.paid y s (d.allReport s y)).1.trans he
  have hg := (terminal_ok d.final_ok).1.1
  have hw : 0 < d.top-ε := by
    change i.ideal ≤ d.top at hg
    cases i <;>norm_num [Plant.ideal,lottery.1] at hg <;>linarith [paired.1,d.small.2]
  exact ⟨(hw.trans_le ht).trans_le (le_add_of_nonneg_right measureReal_nonneg),
    add_le_add (hb _) (hb _)⟩

def only (s y v : Bool) : Set d.Ω :=
  if v = y then d.goal s (d.allReport s y) y else ∅

theorem lower_score (h : d.Observation ν proj s y L) (F : Bool → Set Z)
    (hf : proj y ⁻¹' d.goal s (d.allReport s y) y ⊆ F y) :
    d.score s (d.allReport s y) y (d.only s y) ≤
    (ν.real (L y ∩ F y) + ν.real (L (!y) ∩ F (!y))) / (ν.real (L y)+ν.real (L (!y))) := by
  have hn : (!y) ≠ y := by cases y <;>decide
  obtain ⟨hl,hu⟩ := d.denominator_bounds ν proj s y h
  rw [score,only,if_pos rfl,only,if_neg hn,inter_empty,measureReal_empty,add_zero,
    inter_eq_self_of_subset_right (d.paid y s (d.allReport s y)).2]
  exact div_le_div₀ (add_nonneg measureReal_nonneg measureReal_nonneg)
    ((h.marginal _ _).symm.trans_le ((measureReal_mono (subset_inter (d.lower_projection ν proj s y h) hf)).trans
      (le_add_of_nonneg_right measureReal_nonneg))) hl hu


theorem upper_score (h : d.Observation ν proj s y L) (A : Bool → Set Z)
    (w p : Bool) (hm : ∀ v, MeasurableSet (A v))
    (hf : ∀ z ∈ L y ∩ A y, proj y z ∉ d.incident y → d.endpoint y w p (proj y z)) :
    (ν.real (L y ∩ A y) + ν.real (L (!y) ∩ A (!y))) / (ν.real (L y)+ν.real (L (!y))) ≤
      d.score s (d.allReport s y) y (d.rivals y w p) := by
  let G := fun v => d.cell s (d.allReport s y) v y
  let U := d.rivals y w p
  have he (v : Bool) : proj v ⁻¹' (G v \ U v) ⊆ L v \ A v := by
    intro z hz
    obtain ⟨hl,hu⟩ := (show proj v z ∈ G v \ U v from hz)
    change proj v z ∉ d.rivals y w p v at hu
    by_cases hv : v=y
    · subst v
      rw [rivals,if_pos rfl] at hu
      have hn : proj y z ∉ d.incident y := fun h => hu (Or.inr h)
      have hh := (d.clean y hn).1 quiet
      change (d.actual y s (d.allReport s y y) (proj y z)).signal = some y at hl
      rw [actual,if_pos hh] at hl
      have hz := (h.strobe y z hh).mpr hl
      exact ⟨hz,fun ha => hu (Or.inl (hf z ⟨hz,ha⟩ hn))⟩
    rw [rivals,if_neg hv] at hu
    exact (hu trivial).elim
  have hw (v : Bool) : d.μ.real (G v \ U v) ≤ ν.real (L v \ A v) :=
    (h.marginal _ _).symm.trans_le (measureReal_mono (he v))
  obtain ⟨hl,hg⟩ := d.denominator_bounds ν proj s y h
  have hd := hl.trans_le hg
  have ht := div_le_div₀ (add_nonneg measureReal_nonneg measureReal_nonneg)
    (add_le_add (hw y) (hw (!y))) hl hg
  have hd' : d.denominator s (d.allReport s y) y = d.μ.real (G y)+d.μ.real (G (!y)) := rfl
  have hf₁ (v : Bool) := measureReal_diff_add_inter (μ:=ν) (s:=L v) (hm v)
  have hf₂ (v : Bool) := measureReal_diff_add_inter (μ:=d.μ) (s:=G v) (d.legal_event (U v))
  have hi : d.μ.real (G y \ U y)+d.μ.real (G (!y) \ U (!y)) =
      d.denominator s (d.allReport s y) y - (d.μ.real (G y ∩ U y)+d.μ.real (G (!y) ∩ U (!y))) := by
    linarith [hf₂ y,hf₂ (!y)]
  have hj : ν.real (L y \ A y)+ν.real (L (!y) \ A (!y)) =
      ν.real (L y)+ν.real (L (!y))-(ν.real (L y ∩ A y)+ν.real (L (!y) ∩ A (!y))) := by
    linarith [hf₁ y,hf₁ (!y)]
  rw [hi,hj,sub_div,sub_div,div_self hd.ne',div_self hl.ne'] at ht
  exact (sub_le_sub_iff_left 1).mp ht

end Desk
end Tape
end RenewableSelfRevision.Recovery
