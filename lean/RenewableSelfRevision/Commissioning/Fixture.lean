import RenewableSelfRevision.Commissioning.Deployment

noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Real MeasureTheory Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation RenewableSelfRevision.Recovery.Sizing
open scoped ENNReal Classical

variable {i : Plant} {ε α τ : ℝ} {n K C : ℕ} {d : Desk i n ε α τ}

def force (Z : Shock d) (s b : Bool) (a : Action) (v : Bool) : Set d.Ω :=
  if a = correct i b then {w | Outcome.point i (d.run s (Z s) v w)}
  else {w | (d.run s (Z s) v w).held ∧
    (d.run s (Z s) v w).signal = some b ∧
    d.endpoint v (a.1 && (d.run s (Z s) v w).write) a.2 w}

theorem alternative (Z : Shock d) (s b : Bool) (a : Action) (ha : a ≠ correct i b) :
    d.Allowed s (Z s) b a.1 a.2 (force Z s b a) := by
  intro w hw hn
  have he := hw.2
  rw [force,if_neg ha] at he
  have hy : (d.run s (Z s) b w).write := by
    rw [Desk.run,d.intact _ _ _ hn]
    exact (d.clean b hn).1 .execute
  simpa only [hy,Bool.and_true] using he.2.2

def survivalValue (K C : ℕ) (i : Plant) (s v : Bool) (j : Fin 4) :=
  match i with
  | .catalyst =>
    let B := tank K
    Exchange.margins B.W (B.W-C-B.a-B.b) j
  | .exchange => Routing.endValue K C s v j

theorem floor (hc : C ≤ K) (i : Plant) (s v : Bool) (j : Fin 4) :
    survivalValue K C i s v j ∈ Icc (costFloor i) 1 := by
  cases i
  case catalyst =>
    let B := tank K
    refine ⟨?_,(Exchange.scale (show B.W-C-B.a-B.b ≤ B.W by omega) j).2⟩
    rw [costFloor,survivalValue,Exchange.margins]
    split
    · have h := Account.through_timeout (K:=K) (pref:=0) (rest:=C) (work:=B.W)
        (by omega) 0 (by unfold B;simp)
      simpa [B] using h.2.2.1
    norm_num
  have hh := Exchange.all_margins hc (xor s v) j
  exact ⟨hh.1.le.trans hh.2.1,(Routing.alive hc s v j).2⟩

def physicalTail (Z : Shock d) (hc : C ≤ K) : Tail d Z where
  eligible := force Z
  selected := by intros;simp [force]
  rival := fun s b a _ ha => alternative Z s b a ha
  reading := fun s _ k x => survivalValue K C i s x.1 k
  price := fun _ _ _ _ => floor hc _ _ _ _

theorem guard {H M K : ℕ} {η ε τ : ℝ} {c : Catalyst.Schedule H M η ε τ}
    (l : Layout c) {i : Plant} (d : Desk i c.tests c.e c.level τ)
    (f : Initial.Fixture c.study) (j : ℕ) {P k : ℕ} {β : ℝ}
    (Z : Shock d) (L : Tail d Z) (A : Bank) {old s : Bool} {a g : ℝ}
    (h : Started l d f K (padding c.tests P j K) k β Z L A old s a g)
    {x : d.Cache}
    (hx : 0 < d.startRow s c.repeats
      (loss d f A l.count s c.repeats k (exposure l k) β) x)
    (Y : d.Screen) (w : d.Ω) (hw : w ∈ Y.take true) :
    let D := padding c.tests P j K
    let V := d.journal true (bySign Z) x D
    V.ready w 1 ∧ V.cost w 1 = D ∧ V.endAt w 1 = d.update x true w ∧
    (d.update x true w).1 ≠ x.1 ∧
    ∃ z : History A l.count.n, 0 < chance (values A) z ∧
      Acquired l (d:=d) (Z:=Z) s K D a g old (read A l.count.q z) (denominator A l.count.q z) := by
  intro D V
  obtain ⟨_,⟨p,_,hp⟩,⟨z,hz,hz'⟩⟩ := h.2.2.2.2.2 x hx
  have hu := h.2.2.2.1 z hz'
  obtain ⟨_,_,hr,he,hc',_⟩ := commit hu Y x true hw
  obtain ⟨_,_,hi,_⟩ := gain hu Y x hw f hp (pair 0 (sgn x.1)) 0 rfl rfl
    (by simpa using (unit x.1).le)
  exact ⟨hr,hc',he,hi,z,hz,hu⟩

end RenewableSelfRevision.Commissioning
