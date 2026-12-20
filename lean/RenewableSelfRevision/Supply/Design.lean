import RenewableSelfRevision.Supply.Transitions

/-! Initial fills can depend on the paid installation. A single
sufficiently large cap must work for all labels counted at any fixed
finite horizon. The two local simulation conditions have opposite
directions. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X W : Type}

structure Assembly (X W : Type) where
  S : Type
  [finite : Fintype S]
  μ : S → ℝ
  nn : 0 ≤ μ
  state : S → X
  move : Next S W
attribute [instance] Assembly.finite

structure Design (X W : Type) [Preorder X] where
  entry : Set X
  step : Next X W
  bin : ℕ → Assembly X W
  launch : ∀ B i, 0 < (bin B).μ i → ∃ x ∈ entry, (bin B).state i ≤ x
  lift : ∀ B i w j, (bin B).move i w = some j → ∀ x, (bin B).state i ≤ x →
    ∃ y, step x w = some y ∧ (bin B).state j ≤ y
  prepare : ∀ x ∈ entry, ∀ᶠ B in atTop, ∃ i, 0 < (bin B).μ i ∧ x ≤ (bin B).state i
  replay : ∀ x w y, step x w = some y → ∀ᶠ B in atTop, ∀ i, x ≤ (bin B).state i →
    ∃ j, (bin B).move i w = some j ∧ y ≤ (bin B).state j

namespace Design
variable [Preorder X] (D : Design X W)

def covered (x : X) := ∃ y, installedAt D.entry D.step y ∧ x ≤ y

def issued (B : ℕ) (i : (D.bin B).S) :=
  installedAt {j | 0 < (D.bin B).μ j} (D.bin B).move i

theorem reach_lift {B : ℕ} {i j : (D.bin B).S} (h : arrive (D.bin B).move i j)
    {x : X} (hx : (D.bin B).state i ≤ x) :
    ∃ y, arrive D.step x y ∧ (D.bin B).state j ≤ y := by
  induction h with
  | refl => exact ⟨x,.refl,hx⟩
  | tail _ h ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    obtain ⟨w,hw⟩ := h
    obtain ⟨y,hy,hy'⟩ := D.lift _ _ _ _ hw _ hz'
    exact ⟨y,hz.tail ⟨w,hy⟩,hy'⟩

theorem issued_covered {B : ℕ} {i : (D.bin B).S} (hi : D.issued B i) :
    D.covered ((D.bin B).state i) := by
  obtain ⟨j,hj,h⟩ := hi
  obtain ⟨x,hx,hx'⟩ := D.launch B j hj
  obtain ⟨y,hy,hy'⟩ := D.reach_lift h hx'
  exact ⟨y,⟨x,hx,hy⟩,hy'⟩

theorem reach_replay {x y : X} (h : arrive D.step x y) :
    ∀ᶠ B in atTop, ∀ i, x ≤ (D.bin B).state i →
      ∃ j, arrive (D.bin B).move i j ∧ y ≤ (D.bin B).state j := by
  induction h with
  | refl => exact Eventually.of_forall fun _ i hi => ⟨i,.refl,hi⟩
  | tail _ h ih =>
    obtain ⟨w,hw⟩ := h
    filter_upwards [ih,D.replay _ _ _ hw] with B hB hr
    intro i hi
    obtain ⟨j,hj,hj'⟩ := hB i hi
    obtain ⟨k,hk,hk'⟩ := hr j hj'
    exact ⟨k,hj.tail ⟨w,hk⟩,hk'⟩

theorem reaches {x : X} (hx : D.covered x) :
    ∀ᶠ B in atTop, ∃ i, D.issued B i ∧ x ≤ (D.bin B).state i := by
  obtain ⟨y,⟨z,hz,hy⟩,hxy⟩ := hx
  filter_upwards [D.prepare z hz,D.reach_replay hy] with B hb hr
  obtain ⟨i,hi,hi'⟩ := hb
  obtain ⟨j,hj,hj'⟩ := hr i hi'
  exact ⟨j,⟨i,hi,hj⟩,hxy.trans hj'⟩

variable [Fintype W] {p : W → ℝ}

def matrix (p : W → ℝ) (B : ℕ) := kernel p (D.bin B).move
def rate (p : W → ℝ) (B : ℕ) := peak (D.matrix p B) (D.bin B).μ
def tours (p : W → ℝ) (n : ℕ) (x : X) :=
  expand p D.step (test (fun y => x ≤ y)) n x

theorem accessible (hp : ∀ w, 0 < p w) (B : ℕ) (i : (D.bin B).S) :
    active (D.matrix p B) (D.bin B).μ i ↔ D.issued B i := by
  unfold active reach matrix
  rw [kernel_edge hp]
  rfl

theorem projection (hp : ∀ w, 0 < p w) {B : ℕ} (f : X → ℝ) (hf : 0 ≤ f)
    (g : (D.bin B).S → ℝ) (hg : ∀ i x, (D.bin B).state i ≤ x → g i ≤ f x)
    (n : ℕ) (i) (x : X) (h : (D.bin B).state i ≤ x) :
    expand p (D.bin B).move g n i ≤ expand p D.step f n x := by
  induction n generalizing i x with
  | zero => exact hg i x h
  | succ n ih =>
    rw [expand,expand]
    refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hp _).le
    cases he : (D.bin B).move i w with
    | none => exact value_nonneg (expand_nonneg hp hf n) _
    | some j =>
      obtain ⟨y,hy,hy'⟩ := D.lift _ _ _ _ he x h
      rw [hy]
      exact ih j y hy'

theorem finite_fit (hp : ∀ w, 0 < p w) (f : X → ℝ) (g : ∀ B, (D.bin B).S → ℝ)
    (hg : ∀ B, 0 ≤ g B) (hle : ∀ B i x, x ≤ (D.bin B).state i → f x ≤ g B i)
    (n : ℕ) (x : X) :
    ∀ᶠ B in atTop, ∀ i, x ≤ (D.bin B).state i →
      expand p D.step f n x ≤ expand p (D.bin B).move (g B) n i := by
  induction n generalizing x with
  | zero => exact Eventually.of_forall fun B i hi => hle B i x hi
  | succ n ih =>
    have hw (w : W) : ∀ᶠ B in atTop, ∀ i, x ≤ (D.bin B).state i →
        value (expand p D.step f n) (D.step x w) ≤
          value (expand p (D.bin B).move (g B) n) ((D.bin B).move i w) := by
      cases he : D.step x w with
      | none => exact Eventually.of_forall fun B _ _ => value_nonneg (expand_nonneg hp (hg B) n) _
      | some y =>
        filter_upwards [D.replay _ _ _ he,ih y] with B hr hb
        intro i hi
        obtain ⟨j,hj,hj'⟩ := hr i hi
        rw [hj]
        exact hb j hj'
    filter_upwards [eventually_all.mpr hw] with B hb
    intro i hi
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hb w i hi) (hp w).le

end Design
end RenewableSelfRevision.Supply
