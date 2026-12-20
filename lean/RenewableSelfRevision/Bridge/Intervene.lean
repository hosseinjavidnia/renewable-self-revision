import RenewableSelfRevision.Matched.Press
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
noncomputable section
namespace RenewableSelfRevision.Bridge
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
variable {X M : Type*} [MeasurableSpace X] {ε : ℝ}

abbrev Prob (X : Type*) [MeasurableSpace X] := ProbabilityMeasure X

def mix (h : ε ∈ Icc (0:ℝ) 1) (p q : Prob X) : Prob X :=
  ⟨ENNReal.ofReal (1-ε) • (p : Measure X) + ENNReal.ofReal ε • (q : Measure X),by
    constructor
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_add (sub_nonneg.mpr h.2) h.1,sub_add_cancel,ENNReal.ofReal_one]⟩

abbrev chance (p : Prob X) (s : Set X) := (p : Measure X).real s

theorem affine (h : ε ∈ Icc (0:ℝ) 1) (p q : Prob X) (s : Set X) :
    chance (mix h p q) s = (1-ε)*chance p s + ε*chance q s := by
  unfold chance
  change (ENNReal.ofReal (1-ε) • (p : Measure X) + ENNReal.ofReal ε • (q : Measure X)).real s = _
  simp only [measureReal_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.2),ENNReal.toReal_ofReal h.1]

def effects (I : Set (M × M)) (P : M → Prob X) :=
  {z : ℝ | ∃ d ∈ I, ∃ s : Set X, MeasurableSet s ∧
    z = |chance (P d.1) s - chance (P d.2) s|}

def strength (I : Set (M × M)) (P : M → Prob X) : Option ℝ :=
  if I.Nonempty then some (sSup (effects I P)) else none

variable {I : Set (M × M)} (P : M → Prob X)
theorem no_pair : strength ∅ P = none := by simp [strength]

theorem supported (h : I.Nonempty) : (effects I P).Nonempty := by
  obtain ⟨u,hu⟩ := h
  exact ⟨_,u,hu,∅,MeasurableSet.empty,rfl⟩

theorem bound : ∀ z ∈ effects I P, z ∈ Icc (0:ℝ) 1 := by
  rintro _ ⟨d,_,s,_,rfl⟩
  have hh (m : M) : chance (P m) s ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [(hh d.1).1,(hh d.2).2],
    by linarith [(hh d.1).2,(hh d.2).1]⟩⟩

theorem supremum (h : I.Nonempty) :
    IsLUB (effects I P) (sSup (effects I P)) :=
  isLUB_csSup (supported P h) ⟨1,fun _ hz => (bound P _ hz).2⟩

theorem scales (h : I.Nonempty) (p : Prob X) (he : ε ∈ Icc (0:ℝ) 1) :
    strength I (fun m => mix he p (P m)) = (strength I P).map (ε*·) := by
  have ha (d : M × M) (s : Set X) :
      |chance (mix he p (P d.1)) s-chance (mix he p (P d.2)) s| =
      ε*|chance (P d.1) s-chance (P d.2) s| := by
    rw [affine,affine,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg he.1]
  have hw : effects I (fun m => mix he p (P m)) = (ε*·) '' effects I P := by
    ext z
    constructor
    · rintro ⟨d,hd,s,hs,rfl⟩
      exact ⟨_,⟨d,hd,s,hs,rfl⟩,(ha d s).symm⟩
    rintro ⟨_,⟨d,hd,s,hs,rfl⟩,rfl⟩
    exact ⟨d,hd,s,hs,(ha d s).symm⟩
  simp only [strength,if_pos h,Option.map_some,hw]
  exact congrArg some ((IsLUB.mul_left he.1 (supremum P h)).csSup_eq
    ((supported P h).image _))

theorem detects (d : M × M) (hd : d ∈ I) (h : P d.1 ≠ P d.2) :
    ∃ a ∈ Ioc (0:ℝ) 1, strength I P = some a := by
  have hi : I.Nonempty := ⟨_,hd⟩
  have he : ∃ s, MeasurableSet s ∧ chance (P d.1) s ≠ chance (P d.2) s := by
    by_contra! hn
    apply h
    apply Subtype.ext
    apply Measure.ext
    intro s hs
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (P d.1 : Measure X) s) (measure_ne_top (P d.2 : Measure X) s)).mp (hn s hs)
  obtain ⟨s,hs,hh⟩ := he
  have hw := supremum P hi
  exact ⟨_,⟨(abs_pos.mpr (sub_ne_zero.mpr hh)).trans_le (hw.1 ⟨d,hd,s,hs,rfl⟩),
    hw.2 (fun z hz => (bound P z hz).2)⟩,if_pos hi⟩

end RenewableSelfRevision.Bridge
