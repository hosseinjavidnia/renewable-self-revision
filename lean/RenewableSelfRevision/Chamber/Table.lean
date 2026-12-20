import RenewableSelfRevision.Chamber.Entrance

/-! A finite phase expansion determines when a physical event is
terminal and whether its record qualifies. The controller need not be
able to observe the full phase. Each resolved edge must have the actual
physical destination. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
open Finset Matrix Counting Predictor Renewal Filter Topology
open scoped Matrix.Norms.Operator
variable {X S : Type} {C : Capacity I J} {p : Price I J O}
  {q : I → I → ℝ}

structure Table (I J X S : Type) where
  state : X ⊕ S → State I J
  rates : X → Rates I J
  command : X → Command
  dest : X → Label I J → Option (X ⊕ S)

namespace Table
variable (d : Table I J X S)
def weight (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ) (i : X) :=
  hazard C p q (d.rates i) (d.command i) (d.state (.inl i))

structure Physical (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ) : Prop where
  faithful : ∀ i r y, d.dest i r = some y → ∀ c,
    Enabled C p ⟨d.state (.inl i),c,Event.reaction r⟩ →
    d.state y = out p ⟨d.state (.inl i),c,Event.reaction r⟩
  kinetic : ∀ i, Kinetics (d.rates i)
  copy : ∀ i j, 0 ≤ q i j

inductive Walk (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ) :
    X → List (Step I J O) → X ⊕ S → Prop
  | start (x : X) : Walk C p q x [] (.inl x)
  | extend {x i y c r w} (hw : Walk C p q x w (.inl i))
      (hd : d.dest i r = some y)
      (h : Enabled C p ⟨d.state (.inl i),c,.reaction r⟩)
      (positive : 0 < rate q (d.rates i) (d.command i) c r) :
    Walk C p q x (w ++ [⟨d.state (.inl i),c,.reaction r⟩]) y

variable {d} {x : X} {v : X ⊕ S} {w : List (Step I J O)}

theorem steps (h : Physical d C p q) (hw : d.Walk C p q x w v) :
    Steps C p (d.state (.inl x)) w (d.state v) := by
  induction hw with
  | start => exact .nil _
  | extend _ hd he _ ih =>
    rw [h.faithful _ _ _ hd _ he]
    exact ih.append (.cons he (.nil _))

theorem walking (hw : d.Walk C p q x w v) :
    Resolve.allowed (d.weight C p q) d.dest x v := by
  induction hw with
  | start => exact Relation.ReflTransGen.refl
  | @extend i y c r w _ hd he hp ih =>
    have hv : Resolve.route (d.weight C p q) d.dest i y := by
      refine ⟨r,hd,?_⟩
      rw [weight,enabled_rate _ _ _ _ he]
      exact hp
    cases y with
    | inl j => exact Relation.ReflTransGen.tail ih hv
    | inr j => exact ⟨i,ih,hv⟩

theorem extend_path {i : X} (hw : d.Walk C p q x w (.inl i))
    (hr : Resolve.route (d.weight C p q) d.dest i v) :
    ∃ l, d.Walk C p q x l v := by
  obtain ⟨r,hd,hp⟩ := hr
  obtain ⟨c,he,hc⟩ := hazard_pos _ _ _ hp
  exact ⟨_,.extend hw hd he hc⟩

theorem walk_iff :
    (∃ l, d.Walk C p q x l v) ↔ Resolve.allowed (d.weight C p q) d.dest x v := by
  refine ⟨fun ⟨_,h⟩ => walking h,?_⟩
  have ha (i : X) (hp : Relation.ReflTransGen (Resolve.via (d.weight C p q) d.dest) x i) :
      ∃ l, d.Walk C p q x l (.inl i) := by
    induction hp with
    | refl => exact ⟨[],.start _⟩
    | tail _ he ih => exact extend_path ih.choose_spec he
  cases v with
  | inl i => exact ha i
  | inr j =>
    rintro ⟨y,hp,ht⟩
    exact extend_path (ha y hp).choose_spec ht

variable [Fintype I] [Fintype J] [Fintype X] [Fintype S]
def arrive (d : Table I J X S) (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, flow (Resolve.live (d.weight C p q) d.dest) u *
    Resolve.done (d.weight C p q) d.dest

theorem exact (h : Physical d C p q) (z : S) {t : ℝ} (ht : 0 < t) :
    0 < d.arrive C p q t x z ↔
      ∃ l, d.Walk C p q x l (.inr z) ∧ Steps C p (d.state (.inl x)) l (d.state (.inr z)) := by
  have hn (i r) : 0 ≤ d.weight C p q i r := hazard_nn _ _ _ h.copy (h.kinetic i) r
  rw [arrive,Resolve.timing hn x z ht]
  refine ⟨fun hp => ?_,fun ⟨_,hw,_⟩ => walking hw⟩
  obtain ⟨l,hw⟩ := (walk_iff (d:=d) (C:=C) (p:=p) (q:=q) (x:=x) (v:=.inr z)).mpr hp
  exact ⟨l,hw,steps h hw⟩

end Table
end RenewableSelfRevision.Chamber
