import RenewableSelfRevision.Founding.Sites
import RenewableSelfRevision.Inspection.Canonical
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open Guard Outcome

theorem matches_iff (i : Plant) (p : Path n) :
    let a := outcome i p
    Outcome.completed i a ↔ Outcome.clear a ∧ a.raceWon ∧ a.service ∧ a.clean ∧
      a.apparatus ∧ a.work ∧ a.newRecord = a.flip ∧ a.validated := by
  intro a
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.1.2.1,(wiring _ _).delivered h.1,h.2.2⟩⟩

/-- Under the actual comparison, a covered matched path has no extra
switch. All explicit sign dependencies cancel on that path. -/
theorem symmetric (e s t : Bool) (R S : Bool → d.Ω → Path n) :
    d.goal s R e = d.goal t S e := by
  ext w
  by_cases hw : d.ok e quiet w
  · have hh (v : Bool) (T : Bool → d.Ω → Path n) :
        d.run v T e w = d.nominal e v w := by simp [run,actual,hw]
    change completed i (outcome i (d.run s R e w)) ↔ completed i (outcome i (d.run t S e w))
    rw [hh,hh]
    exact (matches_iff i (d.nominal e s w)).trans (matches_iff i (d.nominal e t w)).symm
  have hu (v : Bool) (T : Bool → d.Ω → Path n) : w ∉ d.goal v T e := by
    intro he
    have hh := he.1.1
    simp [outcome,run,actual,hw] at hh
  exact iff_of_false (hu _ _) (hu _ _)

structure Screen where
  take : Bool → Set d.Ω
  lower : ∀ e, d.strict e ⊆ take e
  upper : ∀ e s R, take e ⊆ d.goal s R e

def guarded : d.Screen where
  take := d.strict
  lower _ := Subset.rfl
  upper := d.strict_paid

def matchedAll : d.Screen where
  take := d.goal false (fun e => d.nominal e false)
  lower e := d.strict_paid e _ _
  upper e s R := (d.symmetric e false s _ R).subset

theorem full_event (e s : Bool) (R : Bool → d.Ω → Path n) :
    d.matchedAll.take e = d.goal s R e := d.symmetric e false s _ R

variable {d} (G : d.Screen)
namespace Screen

theorem bounds (e : Bool) :
    i.strong < d.μ.real (G.take e) ∧ d.μ.real (G.take e) ≤ i.upper := by
  let R : d.Cache → Bool → d.Ω → Path n := fun x j => d.nominal j x.1
  obtain ⟨w,hw,_⟩ := d.exists_login false
  let x := d.login false hw
  exact ⟨(d.strict_bounds e).1.trans_le (measureReal_mono (G.lower e)),
    (measureReal_mono ((G.upper e x.1 (R x)).trans (d.service R x e).1)).trans
      (d.service R x e).2⟩

def row : Ensemble.Readmission d.Cache d.Ω i.lower i.upper where
  law := fun _ _ => d.μ
  prob := fun _ _ => inferInstance
  restore := fun _ e => G.take e
  change := fun _ => G.take true
  endAt := fun x e z => {w | d.update x e w = z}
  unique := by
    intro x e t u h
    exact Set.disjoint_left.mpr fun _ ht hu => h (Eq.trans (Eq.symm ht) hu)
  covers := fun _ _ _ _ => mem_iUnion.mpr ⟨_,rfl⟩
  marked := fun _ => Subset.refl _
  measured := fun _ _ _ => d.legal_event _
  measuredR := fun _ _ => d.legal_event _
  measuredJ := fun _ => d.legal_event _
  lower := fun _ e => i.bounds.2.1.le.trans (G.bounds e).1.le
  upper := fun _ e => (G.bounds e).2
  turn := fun _ => i.bounds.2.1.le.trans (G.bounds true).1.le

end Screen

end RenewableSelfRevision.Recovery.Tape.Desk

