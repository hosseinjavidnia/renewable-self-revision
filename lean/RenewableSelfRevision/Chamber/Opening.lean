import RenewableSelfRevision.Chamber.Table
import RenewableSelfRevision.Renewal.Funding

/-! Test the successor in the state it actually receives. The apparatus
is counted by its latch. The capability is counted by enabled events. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

def payment (p : Price I J O) (r : Step I J O) : Renewal.Transaction :=
  ⟨cost p r.c r.e, input r.e⟩

theorem pays (h : Steps C p x w y) (hx : Bounded C x) (t : ℕ) :
    Renewal.Feasible C.work t x.work (w.map (payment p)) ↔ t ≤ y.work := by
  induction h with
  | nil => simp only [List.map_nil,Renewal.Feasible,and_iff_right hx.1]
  | @cons r _ _ hr _ ih =>
    have ho : min C.work (r.src.work - cost p r.c r.e + input r.e) = (out p r).work :=
      min_eq_right hr.fit.1
    rw [List.map_cons, Renewal.Feasible]
    simp only [payment,and_iff_right hx.1,and_iff_right hr.funded,ho]
    exact ih hr.fit

theorem suffix_test (h : Steps C p x w y) (hx : Bounded C x) (t : ℕ) :
    t ≤ y.work ↔
      Renewal.need t (w.map (payment p)) ≤ x.work ∧
      Renewal.requiredCapacity t (w.map (payment p)) ≤ C.work := by
  rw [← pays h hx,Renewal.feasible_iff,and_iff_right hx.1]

def canStage (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ)
    (r : Rates I J) (x : State I J) :=
  ∃ i, 0 < hazard C p q r .build x (.copy i)

theorem copy_iff {c i : I} (hx : Bounded C x) (hl : Live C x) (ha : x.active = some c) :
    Enabled C p ⟨x,c,.reaction (.copy i)⟩ ↔
      x.spare = none ∧ x.kit = true ∧ p.build c ≤ x.work := by
  refine ⟨fun h => ⟨h.enabledFrom.1,h.enabledFrom.2,h.funded⟩,?_⟩
  rintro ⟨hs,hk,hb⟩
  refine ⟨hx,hl,ha,⟨hs,hk⟩,hb,?_,hx.2.1,hx.2.2.1,?_⟩
  · exact (Nat.sub_le x.work (p.build c)).trans hx.1
  simpa only [out,react,edit,slots,add_zero] using hx.2.2.2

theorem stage_iff {c : I} (hx : Bounded C x) (hl : Live C x) (ha : x.active = some c)
    (q : I → I → ℝ) (r : Rates I J) :
    canStage C p q r x ↔
      x.spare = none ∧ x.kit = true ∧ p.build c ≤ x.work ∧ ∃ i, 0 < r.build c * q c i := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨c',he,hp⟩ := hazard_pos _ _ _ h
    have ha' : x.active = some c' := he.token
    obtain rfl := Option.some.inj (ha'.symm.trans ha)
    obtain ⟨hs,hk,hb⟩ := (copy_iff hx hl ha).mp he
    exact ⟨hs,hk,hb,i,by simpa [rate] using hp⟩
  rintro ⟨hs,hk,hb,i,hp⟩
  refine ⟨i,?_⟩
  rw [enabled_rate q r _ c ((copy_iff (p:=p) (i:=i) hx hl ha).mpr ⟨hs,hk,hb⟩)]
  simpa [rate] using hp

def restore (p : Price I J O) (x : State I J) (c : I) :=
  out p ⟨x,c,.reaction .rebuild⟩

def ready (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ)
    (r : Rates I J) (eligible : State I J → Prop) (supply demand : ℕ) (y : State I J) :=
  y.pocket = false ∧ y.trial = 0 ∧ eligible y ∧ demand ≤ supply ∧ canStage C p q r y

theorem restore_iff {c : I} (h : Enabled C p ⟨x,c,.reaction .rebuild⟩)
    (q : I → I → ℝ) (r : Rates I J) (eligible : State I J → Prop) (supply demand : ℕ) :
    ready C p q r eligible supply demand (restore p x c) ↔
      eligible (restore p x c) ∧ demand ≤ supply ∧ x.spare = none ∧
      p.rebuild + p.erase + p.build c ≤ x.work ∧ ∃ i, 0 < r.build c * q c i := by
  have he := stage_iff (p:=p) (x:=restore p x c) (c:=c) h.fit h.live h.token q r
  have hh : p.rebuild + p.erase ≤ x.work := h.funded
  have hb : p.build c ≤ (restore p x c).work ↔ p.rebuild + p.erase + p.build c ≤ x.work := by
    simp only [restore,out,cost,fee,input]
    omega
  rw [ready,he,hb]
  simp [restore,out,edit,react]

end RenewableSelfRevision.Chamber
