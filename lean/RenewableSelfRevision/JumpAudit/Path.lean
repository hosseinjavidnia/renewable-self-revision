import RenewableSelfRevision.JumpAudit.Limits
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

open Real
variable {X Ω : Type*} [MeasurableSpace Ω] {q : X → X → ℝ} {a : X → ℝ}
    {B D : Set X} {x y : X} {r : List ℝ} {u T : ℝ}

inductive Route (q : X → X → ℝ) (a : X → ℝ) (B D : Set X) (u : ℝ) :
    X → List ℝ → Prop where
  | endAt {x : X} (hx : x ∈ B) : Route q a B D u x []
  | next {x y : X} {s : List ℝ} (hb : x ∉ B) (hd : x ∉ D)
      (hp : 0 < q x y) (ha : a x ≤ u)
      (rest : Route q a B D u y s) : Route q a B D u x (q x y :: s)

def link (q : X → X → ℝ) (D : Set X) (x y : X) := 0 < q x y ∧ y ∉ D

def closureAt (q : X → X → ℝ) (D : Set X) (x : X) : ℕ → Set X
  | 0 => {x}
  | n+1 => closureAt q D x n ∪ {y | ∃ z ∈ closureAt q D x n, link q D z y}

theorem walk : y ∈ ⋃ n, closureAt q D x n ↔ Relation.ReflTransGen (link q D) x y := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing y with
    | zero =>
      have he : y = x := h
      rw [he]
    | succ n ih =>
      rcases h with h | ⟨z,hz,hzy⟩
      · exact ih h
      exact .tail (ih hz) hzy
  intro h
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @tail z y _ h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,Or.inr ⟨z,hn,h⟩⟩

theorem Route.lift (h : Route q a B D u x r) {v : ℝ} (hu : u ≤ v) :
    Route q a B D v x r := by
  induction h with
  | endAt h => exact .endAt h
  | next hb hd hp ha _ ih => exact .next hb hd hp (ha.trans hu) ih

theorem found (hx : x ∉ D) (hy : y ∈ B) (h : y ∈ ⋃ n, closureAt q D x n)
    (a : X → ℝ) : ∃ r u, 0 ≤ u ∧ Route q a B D u x r := by
  rw [walk] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],0,le_rfl,.endAt hy⟩
  | @head x z hxz _ ih =>
    by_cases h : x ∈ B
    · exact ⟨[],0,le_rfl,.endAt h⟩
    obtain ⟨r,u,hu,hr⟩ := ih hxz.2
    exact ⟨_,max (a x) u,hu.trans (le_max_right _ _),
      .next h hx hxz.1 (le_max_left _ _) (hr.lift (le_max_right _ _))⟩

structure Race (q : X → X → ℝ) (a : X → ℝ) (B D : Set X) (P : X → ℝ → ℝ) : Prop where
  rate : ∀ i j, 0 ≤ q i j
  cdf : ∀ i, Monotone (P i)
  nn : ∀ i t, 0 ≤ P i t
  target : ∀ i ∈ B, ∀ t, 0 ≤ t → P i t = 1
  first : ∀ i, i ∉ B → i ∉ D → ∀ t, 0 ≤ t →
    HasSum (fun j => ∫ s in (0:ℝ)..t, exp (-(a i)*(t-s)) * q i j * P j s) (P i t)

theorem Route.pos (h : Route q a B D u x r) : 0 < r.prod := by
  induction h with
  | endAt _ => simp
  | next _ _ hp _ _ ih => exact mul_pos hp ih
end RenewableSelfRevision.JumpAudit
