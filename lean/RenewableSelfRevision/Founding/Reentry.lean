import RenewableSelfRevision.Founding.Latch
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)
open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset
variable {F γ b u q : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
variable (A : d.Ready F γ s l loss)
variable (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower)

open Guard Outcome
variable (R : d.Cache → Bool → d.Ω → Path n) (D : ℝ)

/-- The physical latch uses the installed detent and actual measured
record. A service can pass this test even when the inference was wrong. -/
def admitted (x : d.Cache) (e : Bool) :=
  {w | (d.journal e R x D).ready w 1}
def credited (x : d.Cache) :=
  Link.returned (d.journal true R x D) D univ

theorem operational (x : d.Cache) (e : Bool) :
    d.matchedAll.take e ⊆ d.admitted R D x e ∧
    d.admitted R D x e ⊆ d.delivered R x e := by
  refine ⟨fun w hw => (d.matchedAll.journal_hit R D x e w hw).1,fun w hw => ?_⟩
  exact hw.2.1.1

theorem local_mark (x : d.Cache) :
    d.matchedAll.take true ⊆ d.credited R D x ∧
    d.credited R D x ⊆ d.admitted R D x true := by
  constructor
  · intro w hw
    obtain ⟨k,hp,hr,ha,hc,hm,_⟩ := (d.matchedAll.journal_hit R D x true w hw).2.2
    exact ⟨k,hp,hr,ha,hc,hm,trivial⟩
  rintro w ⟨k,_,hr,_⟩
  have hh : k = 1 := hr.1
  subst k
  exact hr

def operating : Readmission d.Cache d.Ω i.lower i.upper where
  law := fun _ _ => d.μ
  prob := fun _ _ => inferInstance
  restore := d.admitted R D
  change := d.credited R D
  endAt := fun x e z => {w | (d.journal e R x D).endAt w 1 = z}
  unique := by
    intro x e t v h
    exact Set.disjoint_left.mpr fun _ ht hv => h (Eq.trans (Eq.symm ht) hv)
  covers := fun _ _ _ _ => mem_iUnion.mpr ⟨_,rfl⟩
  marked := fun x => (d.local_mark R D x).2
  measured := fun _ _ _ => d.legal_event _
  measuredR := fun _ _ => d.legal_event _
  measuredJ := fun _ => d.legal_event _
  lower := fun x e => i.bounds.2.1.le.trans ((d.matchedAll.bounds e).1.le.trans
    (measureReal_mono (d.operational R D x e).1))
  upper := fun x e => (measureReal_mono (d.operational R D x e).2).trans (d.service R x e).2
  turn := fun x => i.bounds.2.1.le.trans ((d.matchedAll.bounds true).1.le.trans
    (measureReal_mono (d.local_mark R D x).1))

def usable (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower) : Machine d.Cache b u q i.lower i.upper :=
  (d.operating R D).machine hb hu hq hc i.bounds.2.2.2.2.1 (d.start F γ s l loss)
    (d.paid_row A).2.1 (d.paid_row A).2.2.2.2

theorem nested (Y : d.Screen) :
    (∀ x z, Y.row.K x z ≤ (d.operating R D).K x z) ∧
    (∀ x z, Y.row.J x z ≤ (d.operating R D).J x z) := by
  have h (x z : d.Cache) (e : Bool) : Y.row.fibre x e (Y.row.restore x e) z ≤
      (d.operating R D).fibre x e ((d.operating R D).restore x e) z := by
    apply measureReal_mono (μ:=d.μ)
    rintro w ⟨hw,hz⟩
    obtain ⟨hm,he,_⟩ := Y.journal_hit R D x e w hw
    exact ⟨hm,he.trans hz⟩
  refine ⟨fun x z => div_le_div_of_nonneg_right (add_le_add (h x z _) (h x z _))
    (by norm_num),fun x z => div_le_div_of_nonneg_right ?_ (by norm_num)⟩
  apply measureReal_mono (μ:=d.μ)
  rintro w ⟨hw,hz⟩
  obtain ⟨_,he,k,hf,hr,ha,hc,hm,_⟩ := Y.journal_hit R D x true w hw
  exact ⟨⟨k,hf,hr,ha,hc,hm,trivial⟩,he.trans hz⟩

end RenewableSelfRevision.Recovery.Tape.Desk

