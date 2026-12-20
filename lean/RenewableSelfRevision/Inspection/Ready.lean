import RenewableSelfRevision.Inspection.Core

/-! Composition and marked supply under the all-guards restriction. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)

def tightKernel (b : Bool) : Kernel d.Cache d.Cache where
  toFun x := (d.μ.restrict (d.strict b)).map (d.update x b)
  measurable' := measurable_of_countable _

theorem tight_paths (x : d.Cache) (A : Set d.Cache) :
    d.tightKernel b x A = d.μ ((d.update x b ⁻¹' A) ∩ d.strict b) := by
  change Measure.map _ _ _ = _
  rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite A).measurableSet,
    Measure.restrict_apply (d.legal_event _)]

theorem tight_sub (R : d.Cache → Bool → d.Ω → Path n) (x : d.Cache) (A : Set d.Cache) :
    d.tightKernel b x A ≤ d.kernel R b x A := by
  rw [tight_paths,paths]
  exact measure_mono (inter_subset_inter_right _ (d.strict_paid _ _ _))

theorem tight_mass (x : d.Cache) :
    d.tightKernel b x univ = d.μ (d.strict b) := by
  rw [tight_paths,preimage_univ,univ_inter]

theorem tight_lower (x : d.Cache) :
    ENNReal.ofReal i.strong < d.tightKernel b x univ := by
  rw [tight_mass]
  have h := (d.strict_bounds b).1
  exact ((ENNReal.ofReal_lt_ofReal_iff ((i.bounds.1.trans i.bounds.2.1).trans h)).mpr h).trans_le
    ENNReal.ofReal_toReal_le

theorem tight_prescribed (ν : Measure d.Cache) (w : List Bool) :
    ν univ * (ENNReal.ofReal i.lower)^w.length ≤
      Renewal.advance (w.map d.tightKernel) ν univ := by
  apply i.prescribed _ MeasurableSet.univ
  intro b x _
  exact (ENNReal.ofReal_le_ofReal (i.bounds.2.1.le)).trans (d.tight_lower b x).le

def tightAdmission : Ensemble.Readmission d.Cache d.Ω i.lower i.upper where
  law := fun _ _ => d.μ
  prob := fun _ _ => inferInstance
  restore := fun _ b => d.strict b
  change := fun _ => d.strict true
  endAt := fun s b t => {w | d.update s b w = t}
  unique := by
    intro s b t u h
    exact Set.disjoint_left.mpr fun _ ht hu => h (Eq.trans (Eq.symm ht) hu)
  covers := fun s b _ _ => mem_iUnion.mpr ⟨_,rfl⟩
  marked := fun _ => Subset.refl _
  measured := fun _ _ _ => d.legal_event _
  measuredR := fun _ _ => d.legal_event _
  measuredJ := fun _ => d.legal_event _
  lower := fun _ b => i.bounds.2.1.le.trans (d.strict_bounds b).1.le
  upper := fun _ b => (d.strict_bounds b).2
  turn := fun _ => i.bounds.2.1.le.trans (d.strict_bounds true).1.le

theorem tight_change (x : d.Cache) {w : d.Ω} (h : w ∈ d.tightAdmission.change x) :
    let a := outcome i (d.nominal true x.1 w)
    (d.update x true w).1 ≠ x.1 ∧ a.service ∧ a.released ∧ a.newRecord ∧
      a.validated ∧ a.apparatus ∧ a.work ∧ a.clean ∧
      (i = .catalyst → a.moved = 1 ∧ a.assessed = 1 ∧ a.pilot) := by
  let R : d.Cache → Bool → d.Ω → Path n := fun y v => d.nominal v y.1
  have hw : w ∈ d.strict true := h
  have hh := d.change R x (d.strict_paid true x.1 (R x) hw)
  dsimp only [run] at hh
  rw [d.intact _ _ _ hw.2] at hh
  exact hh

theorem tight_stay (x : d.Cache) {w : d.Ω} (h : w ∈ d.tightAdmission.restore x false) :
    let a := outcome i (d.nominal false x.1 w)
    d.update x false w = x ∧ a.service ∧ a.intact ∧ a.installed = x.1 ∧
      a.moved = 0 ∧ a.newRecord = false ∧ a.released = false ∧
      a.apparatus ∧ a.work ∧ a.clean := by
  have hq := (d.strict_witness false x.1 w h).2.2.2.2.2.2.2.2
  exact ⟨rfl,stay hq rfl⟩

open Hardware.Lane in
theorem tight_joint {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (s : Bool) (c : Limits) (pattern formed : Set Ξ)
    (hc : c.Chain ν pattern twice formed)
    {p : ℝ} (hp : p ∈ Icc (0.998:ℝ) 1) {l : ℕ} (hl : (0.51:ℝ)^l < 0.001)
    (signs : List Bool) :
    let k := c.chance twice * 0.995 * (i.lower/2)^signs.length
    0 < k ∧ ENNReal.ofReal (k * ν.real pattern) ≤ (2⁻¹:ℝ≥0∞)^signs.length *
      Renewal.advance (signs.map d.tightKernel) (d.founder p (ν.real formed) s l) univ :=
  conjunction (μ:=ν) (J:=Unit) i c pattern formed hc univ MeasurableSet.univ _
    (d.reached hp s hl measureReal_nonneg) d.tightKernel (fun _ _ => d.μ)
    (fun _ _ => inferInstance) (fun b x _ => ⟨d.tightCheck b,(d.tight_mass b x).symm.le⟩)
    signs

end RenewableSelfRevision.Recovery.Tape.Desk

