import RenewableSelfRevision.Commissioning.Program
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset RenewableSelfRevision.Commit RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {H M K D : ℕ} {η ε τ a g : ℝ} {c : Catalyst.Schedule H M η ε τ}
    {l : Layout c} {i : Plant} {d : Desk i c.tests c.e c.level τ}
    {Z : Shock d} {s old : Bool} {y z : Readings}

def bySign (Z : Shock d) (x : d.Cache) := Z x.1

theorem commit (h : Acquired l (d:=d) (Z:=Z) s K D a g old y z)
    (Y : d.Screen) (x : d.Cache) (b : Bool) {w : d.Ω} (hw : w ∈ Y.take b) :
    let J := d.journal b (bySign Z) x D
    let p := d.run x.1 (Z x.1) b w
    authorize l i K y z p.signal = b ∧ execute l i K y z p = p ∧
    J.ready w 1 ∧ J.endAt w 1 = d.update x b w ∧ J.cost w 1 = D ∧
    w ∈ Desk.Link.returned J D {d.update x b w} ∧
    (b → Desk.references d.offset (d.reading b w) ∧ (∀ j, d.receipt b j w)) := by
  intro J p
  obtain ⟨hu,hv,ht⟩ := Y.journal_hit (bySign Z) D x b w hw
  obtain ⟨hf,hr,_,he,_⟩ := Y.release (bySign Z) x b w hw
  obtain ⟨ha,hp⟩ := controls h x.1 b w
  have hh : p.signal = some b := (Y.upper b x.1 (Z x.1) hw).1.2.1.trans (congrArg some hf)
  refine ⟨ha.trans ?_,hp,hu,hv,rfl,ht,fun hb => he (hr.trans hb)⟩
  change Outcome.issued p.signal = b
  rw [hh]
  cases b <;>rfl

theorem gain (h : Acquired l (d:=d) (Z:=Z) s K D a g old y z)
    (Y : d.Screen) (x : d.Cache) {w : d.Ω} (hw : w ∈ Y.take true)
    (f : Initial.Fixture c.study) {k : ℕ} {p : Data (f.tests i) k}
    (hp : p ∈ f.credit i k) (θ v : V)
    (hx : θ true = sgn x.1) (hz : v false = 0) (ht : |(θ+v) true| ≤ 1) :
    let y' := d.update x true w
    let slope₀ := 2*f.slope (f.numbers i p)
    ∃ hf : 0 < slope₀,
    let wgt := W x.1 l.r y (Layout.initial K i)
    let j := real (slope x.1 (l.step i) y false)
    let k := real (slope x.1 (l.step i) y true)
    let grad := rateRow wgt j k
    let Δ := (-(2/max |grad false| |grad true|)) • grad
    let F := Commit.loss wgt (real (base x.1 y)) j k θ 0
    let T := Learning.residual (node 0) (node 5) (v-P Δ) (Δ-P Δ)
    let duty := Outcome.outcome i (execute l i K y z (d.run x.1 (Z x.1) true w))
    (θ+P Δ) true = sgn y'.1 ∧ y'.1 ≠ x.1 ∧ y'.1 = duty.installed ∧
    duty.released ∧ duty.newRecord ∧ duty.validated ∧ duty.service ∧
    duty.work ∧ duty.apparatus ∧ duty.clean ∧
    (d.record slope₀ hf y').fixedSlope = (d.record slope₀ hf x).fixedSlope ∧
    0 < F θ - F (θ+Δ) ∧ (F θ - F (θ+P Δ))/(F θ - F (θ+Δ)) ∈ Ioo (0.99:ℝ) 1 ∧
    θ+P Δ+T 5 = θ+Δ ∧ θ+P Δ+T 0 = θ+v ∧ θ+P Δ+T 10 = θ+P Δ ∧
    (∀ D' h' t (r : ℝ), behaviour D' h' t (θ+r • P Δ) = behaviour D' h' t θ) := by
  intro y' slope₀
  have hf : 0 < slope₀ := by unfold slope₀;linarith [hp.1.2.2,f.hs]
  have hm := h.model x.1
  refine ⟨hf,?_⟩
  rw [(controls h x.1 true w).2]
  exact Y.operative_gain (bySign Z) x hw (W x.1 l.r y (Layout.initial K i))
    (real (base x.1 y)) _ _ θ v hm.direction (hm.error false) (hm.error true)
    hx hz ht 0 5 10 (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])
    (by norm_num [Real.dist_eq]) hf

end RenewableSelfRevision.Commissioning
