import RenewableSelfRevision.HistoricalInformation.Extension
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Set Filter Topology Relation
open scoped Classical
variable {X Y : Type*} {R : X → X → Prop} {A : Set X} {v u : X → Bool} {x y : X}

theorem fresh [Nonempty X] [Nonempty Y] (u : X → Bool) :
    ∃ f g : X → Option Y, (∀ x,(f x).isSome=u x) ∧ (∀ x,(g x).isSome = !(u x)) ∧ f ≠ g := by
  let e := Classical.arbitrary Y
  let lift := fun b : Bool => if b then some e else none
  refine ⟨fun x => lift (u x),fun x => lift (!u x),?_,?_,?_⟩
  · intro x;dsimp only;cases u x <;>rfl
  · intro x;dsimp only;cases u x <;>rfl
  · intro h
    let x := Classical.arbitrary X
    have hh : lift (u x) = lift (!u x) := congrFun h x
    cases hu : u x <;>simp [lift,hu] at hh

def respects (R : X → X → Prop) (v : X → Bool) := ∀ x y, R x y → v x = v y

theorem along (hv : respects R v) (h : EqvGen R x y) : v x = v y := by
  induction h with
  | rel x y he => exact hv x y he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem covered (hv : respects R v) (hu : respects R u) (ha : EqOn v u A)
    (hh : ∀ x,∃ a ∈ A,EqvGen R x a) : v=u := by
  ext x
  obtain ⟨a,h,e⟩ := hh x
  exact (along hv e).trans ((ha h).trans (along hu e).symm)

theorem conflict (hv : respects R v) (hx : v x = true) (hy : v y = false)
    (h : EqvGen R x y) : False := by
  have he := along hv h
  rw [hx,hy] at he
  contradiction

theorem free_class (hv : respects R v) (hx : ∀ a ∈ A,¬EqvGen R x a) (b : Bool) :
    ∃ w, respects R w ∧ EqOn w v A ∧ w x = b ∧ ∀ z,¬EqvGen R x z → w z = v z := by
  let w := fun z => if EqvGen R x z then b else v z
  refine ⟨w,?_,fun a ha => if_neg (hx a ha),if_pos (.refl x),fun z h => if_neg h⟩
  intro i j h
  have e : EqvGen R x i ↔ EqvGen R x j :=
    ⟨fun h' => .trans _ _ _ h' (.rel _ _ h),fun h' => .trans _ _ _ h' (.symm _ _ (.rel _ _ h))⟩
  simp [w,e,hv i j h]

section Paths
variable [TopologicalSpace X]

theorem path_value (hv : Continuous v) (h : Joined x y) : v x = v y :=
  isPreconnected_connectedComponent.constant hv.continuousOn mem_connectedComponent
    (pathComponent_subset_component x h)

theorem path_respects (hv : Continuous v) (hr : respects R v) :
    respects (fun x y => Joined x y ∨ R x y) v :=
  fun _ _ h => h.elim (path_value hv) (hr _ _)

theorem clopen_union [LocPathConnectedSpace X] (hr : ∀ x y, Joined x y → R x y)
    (hv : respects R v) : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro x
  apply ContinuousAt.congr (f:=fun _ => v x) continuousAt_const
  filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)]
    with y hy using hv x y (hr x y hy)

theorem transport_free [LocPathConnectedSpace X] (hv : Continuous v) (hr : respects R v)
    (hx : ∀ a ∈ A, ¬EqvGen (fun i j => Joined i j ∨ R i j) x a) (b : Bool) :
    ∃ w, Continuous w ∧ respects R w ∧ EqOn w v A ∧ w x = b := by
  obtain ⟨w,hw,ha,he,_⟩ := free_class (path_respects hv hr) hx b
  exact ⟨w,clopen_union (fun _ _ h => Or.inl h) hw,
    fun _ _ h => hw _ _ (Or.inr h),ha,he⟩

end Paths

def digit (b : Bool) : ℝ := if b then 1 else 0

theorem equal_digit {a b : Bool} (h : dist (digit a) (digit b) < 1) : a=b := by
  cases a <;>cases b <;>norm_num [digit,Real.dist_eq] at *

theorem compact_transfer [PseudoMetricSpace X] [CompactSpace X] (hv : Continuous v) :
    ∃ δ > 0,∀ x y : X,dist x y < δ → v x = v y := by
  have hd : Continuous digit := continuous_of_discreteTopology
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hd.comp hv)) 1 one_pos
  exact ⟨δ,hδ,fun _ _ h => equal_digit (hh h)⟩

variable [MetricSpace Y]

def carry (σ : ℕ → Y → Y) (e : Y) : ℕ → Y
  | 0 => e
  | n+1 => σ n (carry σ e n)

theorem error_sum (σ : ℕ → Y → Y) (hs : ∀ i, Isometry (σ i)) (c : ℕ → Y)
    (q : ℕ → ℝ) (n : ℕ) (h : ∀ i < n,dist (c (i+1)) (σ i (c i)) ≤ q i) :
    dist (c n) (carry σ (c 0) n) ≤ ∑ i ∈ Finset.range n,q i := by
  induction n with
  | zero => simp [carry]
  | succ n ih =>
    rw [carry,Finset.sum_range_succ,add_comm _ (q n)]
    apply (dist_triangle _ (σ n (c n)) _).trans
    rw [(hs n).dist_eq]
    exact add_le_add (h n (by omega)) (ih (fun _ hi => h _ (by omega)))

omit [MetricSpace Y] in
theorem loop (σ : ℕ → Y → Y) (c : ℕ → Y) (n : ℕ)
    (h : ∀ i < n,c (i+1) = σ i (c i)) (he : c n=c 0) : carry σ (c 0) n=c 0 := by
  suffices hh : carry σ (c 0) n = c n from hh.trans he
  clear he
  induction n with
  | zero => rfl
  | succ n ih => rw [carry,ih (fun _ hi => h _ (by omega)),h n (by omega)]

end RenewableSelfRevision.HistoricalInformation
