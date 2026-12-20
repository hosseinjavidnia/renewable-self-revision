import RenewableSelfRevision.Commissioning.Layout

noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset RenewableSelfRevision.Commit RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {H M K D : ℕ} {η ε τ a g : ℝ} {c : Catalyst.Schedule H M η ε τ}
    (l : Layout c) {i : Plant} {d : Desk i c.tests c.e c.level τ}
    {Z : Shock d} (L : Tail d Z) (s : Bool)

def book (K D : ℕ) (a g : ℝ) :=
  truth L s (l.response K D a g i (Layout.prior Z))

def checked (i : Plant) (K : ℕ) (y z : Readings) :=
  (∀ j, 1/5 ≤ z j) ∧ (∀ b v, permit i v b l.r y) ∧
  (∀ v, accepts v (fitted v l.r (l.step i) y (Layout.initial K i)))

def authorize (i : Plant) (K : ℕ) (y z : Readings) (signal : Option Bool) : Bool :=
  if checked l i K y z then Outcome.issued signal else false

def execute (i : Plant) (K : ℕ) (y z : Readings) (p : Outcome.Path c.tests) :=
  {p with
    write := p.write && decide (checked l i K y z),
    displacement := p.displacement && decide (checked l i K y z)}

structure Acquired (K D : ℕ) (a g : ℝ) (old : Bool) (y z : Readings) : Prop where
  installation : install i old y = s
  licensed : checked l i K y z
  model : ∀ v, Fit v l.r (l.step i) y (Layout.initial K i)
    (Layout.column c K D a g i (Layout.prior Z) v) (Layout.signal c i)

variable {l L s} {old : Bool} {y z : Readings}
theorem controls (h : Acquired l (d:=d) (Z:=Z) s K D a g old y z) (v b : Bool) (w : d.Ω) :
    let p := d.run v (Z v) b w
    authorize l i K y z p.signal = Outcome.issued p.signal ∧ execute l i K y z p = p := by
  intro p
  simp [authorize,execute,h.licensed]

theorem retained (L : Tail d Z)
    (ha : a ∈ Icc (0:ℝ) 0.001) (hg : g ∈ Icc (0:ℝ) 1) (hd : D ≤ K)
    (hs : d.Socket) (hl : d.socket false = race 0.00045)
    (ho : i = .exchange → old = s) {A : Bank}
    (he : close A l.r (book l L s K D a g))
    {x : History A l.count.n} (hx : sound A (c.level/148) x) :
    Acquired l (d:=d) (Z:=Z) s K D a g old (read A l.count.q x) (denominator A l.count.q x) := by
  let F := book l L s K D a g
  let y := read A l.count.q x
  have hr := l.tol.2
  obtain ⟨T⟩ := L.sound (F:=F) (fun _ _ => rfl)
  have hy : ∀ j, |(y j:ℝ)-F j| ≤ l.r := fun j => (accurate A he l.count hx j).2
  have hf (v : Bool) := l.gradient Z ha hg hd v (F:=F) rfl
    (y:=y) (fun j => hy (board v j)) (urgency T v hy)
  exact ⟨installed (by linarith : (l.r:ℝ) ≤ 0.005) he l.count hx
      (located_at L s _ hl) old ho,
    ⟨fun j => (accurate A he l.count hx j).1,fun b v => endpoints T v b hs hr.le hy,
      fun v => (hf v).readable⟩,hf⟩

theorem measured (L : Tail d Z) (l : Layout c) (s : Bool)
    (ha : a ∈ Icc (0:ℝ) 0.001) (hg : g ∈ Icc (0:ℝ) 1) (hd : D ≤ K) :
    ∃ A : Bank, close A l.r (book l L s K D a g) ∧
      ∀ j, (A j).pulse.value = normal d Z j := by
  obtain ⟨A,h,hc⟩ := provision L s _ (l.funded Z ha hg hd)
  exact ⟨A,hc _ l.tol.1.le,fun j => (h j).2⟩

end RenewableSelfRevision.Commissioning
