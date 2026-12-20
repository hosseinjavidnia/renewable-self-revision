import RenewableSelfRevision.Commissioning.Robust
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Real MeasureTheory Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation RenewableSelfRevision.Recovery.Tape.Design
open scoped ENNReal Classical
local instance : DecidableEq Index := fun _ _ => Classical.propDecidable _

variable {H M K D k : ℕ} {η ε τ a g : ℝ} {c : Catalyst.Schedule H M η ε τ}
    (l : Layout c) {i : Plant} (d : Desk i c.tests c.e c.level τ)
    (f : Initial.Fixture c.study)

def exposure (k : ℕ) :=
  ((1 + 74*l.count.n + 5*k + c.repeats:ℕ):ℝ)*(4*c.study.T+10)

theorem duration (k : ℕ) : 0 < exposure l k := by
  apply mul_pos (by positivity)
  linarith [c.study.ht]

def Started (K D k : ℕ) (β : ℝ) (Z : Shock d) (L : Tail d Z) (A : Bank)
    (old s : Bool) (a g : ℝ) :=
  let T := exposure l k
  let c₀ := (f.bank i k).prob.real (f.credit i k)
  let L₀ := loss d f A l.count s c.repeats k T β
  0.995 < d.entrant s c.repeats L₀ ∧ d.Support s c.repeats L₀ ∧
  close A l.r (book l L s K D a g) ∧
  (∀ x : History A l.count.n, sound A (c.level/148) x →
    Acquired l (d:=d) (Z:=Z) s K D a g old (read A l.count.q x) (denominator A l.count.q x)) ∧
  (∀ x : d.Cache, ∀ V : History A l.count.n → ℝ, ∀ v : ℝ,
      (∀ z, sound A (c.level/148) z → V z = v) →
      (∑ z, paid A (c.level/148) z *
        (d.applicant (install i old (read A l.count.q z)) c.repeats x*c₀*exp (-(β*T))*V z)) =
          d.startRow s c.repeats L₀ x*v) ∧
  ∀ x : d.Cache, 0 < d.startRow s c.repeats L₀ x →
    (∃ (w : d.Ω) (h : w ∈ d.steady true), x = d.login s (d.records h)) ∧
    (∃ p : Data (f.tests i) k, 0 < chance (f.tests i) p ∧ p ∈ f.credit i k) ∧
    (∃ z : History A l.count.n, 0 < chance (values A) z ∧ sound A (c.level/148) z)

theorem exists_pos_of_sum_pos {X : Type*} {S : Finset X} {v : X → ℝ}
    (h : 0 < ∑ x ∈ S, v x) : ∃ x ∈ S, 0 < v x := by
  by_contra! hh
  exact h.not_ge (sum_nonpos hh)

theorem start {β : ℝ} (hk : 0 < k) (hw : radius c.level k < f.threshold)
    (hβ : 0 < β) (ht : β*exposure l k = 0.0005)
    (Z : Shock d) (L : Tail d Z) (A : Bank) (old s : Bool) (ho : i = .exchange → old = s)
    (ha : a ∈ Icc (0:ℝ) 0.001) (hg : g ∈ Icc (0:ℝ) 1) (hd : D ≤ K)
    (hs : d.Socket) (hl : d.socket false = race 0.00045)
    (he : close A l.r (book l L s K D a g)) :
    Started l d f K D k β Z L A old s a g := by
  have hc := (support d f A l.count s c.repeats hk hw (duration l k) hβ ht).1
  have hi := c.retry
  have hb := d.start_bounds hi hc
  have hu : (l.r:ℝ) ≤ 0.005 := by linarith [l.tol.2]
  refine ⟨hb.1.1,hc,he,fun _ => retained L ha hg hd hs hl ho he,
    fun x V v hv => one_bank d f A l.count _ hk hw (duration l k) hβ ht hu he
      (located_at L s _ hl) ho x V v hv,fun x hx =>
      ⟨d.comes_from (hx.trans_le (hb.2 x).2),?_,?_⟩⟩
  · have hm := f.guaranteed i hk d.legal hw
    rw [Slot.freq] at hm
    have hh := lt_of_lt_of_le (show 0 < 1-5*c.level by linarith [d.small.2,d.share.2]) hm
    obtain ⟨p,_,hp⟩ := exists_pos_of_sum_pos hh
    split at hp
    · exact ⟨p,hp,‹_›⟩
    exact False.elim (lt_irrefl _ hp)
  have hh := lt_of_lt_of_le (show 0 < 1-c.level by linarith [d.small.2,d.share.2])
    (credit A l.count).1
  obtain ⟨z,_,hz⟩ := exists_pos_of_sum_pos hh
  unfold paid at hz
  split at hz
  · exact ⟨z,hz,‹_›⟩
  exact False.elim (lt_irrefl _ hz)

end RenewableSelfRevision.Commissioning
