import RenewableSelfRevision.TrialAudit.Path
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical
open Finset
namespace Net
variable {S : Type} {g : Net S} {x y z : State S} {u v : List (Op S)}

theorem continuity (hu : x.unused = false) (hy : Path g x u y) (hz : Path g y v z)
    (he : z.live.Nonempty) : y.live.Nonempty := by
  have hn : y.unused = false := by
    clear he hz
    induction hy with
    | endAt => exact hu
    | @next s t i u _ _ ih => exact ih (by cases i <;> simp [move,hu])
  by_contra! h
  exact he.ne_empty (hz.passive (not_nonempty_iff_eq_empty.mp h) hn).1

def switched : Op S → ℕ
  | .invert .. => 1
  | _ => 0
theorem switch_count (f : Op S → ℕ) (u : List (Op S)) (i : Op S) :
    amount f (i::u) = f i+amount f u := rfl
theorem same (f : Op S → ℕ) (n : ℕ) {i : Op S} (hi : f i = 0) :
    amount f (List.replicate n i) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,switch_count,ih,hi,Nat.zero_add]

variable [Fintype S]
structure Capable (g : Net S) : Prop where
  active : g.enabled
  span : ∀ i j, Relation.ReflTransGen g.arcs i j
  shell : g.shell g.start
  second : ∃ t, t ≠ g.start ∧ g.shell t
  intake : ∃ t, g.intake t
  mount : ∀ z, ∃ t, g.mount t z
  change : ∀ z, ∃ t, g.switch t z
  allow : ∀ z, g.allow z z
  fits : g.cost < g.capacity
  positive : 0 < g.cost
  damage : g.shellLoss

theorem Capable.repair (h : Capable g) (i : S) :
    ∃ j ∈ univ.erase i, g.arcs j i := by
  obtain ⟨_,he,_⟩ := h.second
  exact (GraphAudit.connects h.span he).1 i

theorem replenish (h : Capable g) (z : Bool) {i : S} (hi : g.intake i) {a n : ℕ}
    (hn : a+n = g.capacity) :
    Path g (steady z a) (List.replicate n (.charge i)) (g.armed z) := by
  induction n generalizing a with
  | zero => simp only [Nat.add_zero] at hn; subst a; exact .endAt
  | succ n ih =>
    rw [List.replicate_succ]
    exact .next ⟨rfl,mem_univ _,hi,show a < g.capacity by omega,z,rfl,h.allow z⟩
      (ih (a:=a+1) (by omega))

theorem prepare (h : Capable g) (z : Bool) :
    ∃ u, Path g (bring S univ z) u (g.armed z) ∧ u.length = g.capacity+1 ∧
      amount switched u = 0 := by
  obtain ⟨i,hi⟩ := h.intake
  obtain ⟨j,hj⟩ := h.mount z
  exact ⟨.add j z :: List.replicate g.capacity (.charge i),
    .next ⟨rfl,mem_univ _,hj⟩ (replenish h z hi (Nat.zero_add _)),
    by simp,by rw [switch_count,same switched _ (by rfl)]; rfl⟩

theorem grow {A : Finset S} {k : ℕ} (h : HistoricalFormation.extendsBy g.arcs A k univ)
    (z : Bool) :
    ∃ u, Path g (bring S A z) u (bring S univ z) ∧ u.length = k ∧ amount switched u = 0 := by
  generalize he : (univ : Finset S) = B at h ⊢
  induction h with
  | endAt => exact ⟨[],.endAt,rfl,rfl⟩
  | @next A B n i j hi hj e _ ih =>
    obtain ⟨u,hu,hl,hk⟩ := ih he
    exact ⟨.grow i j::u,.next ⟨rfl,hi,hj,e⟩ hu,by simp [hl],
      by rw [switch_count,hk];rfl⟩

end Net
end RenewableSelfRevision.TrialAudit
