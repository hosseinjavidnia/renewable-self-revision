import RenewableSelfRevision.Supply.Exponent
import Mathlib.Order.WellQuasiOrder

/-! Discrete stock and finite modes give the required well-quasi-order.
Finite branching converts unbounded lengths to a single comparable
pair along one feasible history. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {I J X W : Type}

structure Store (I J : Type) where
  mode : I
  fill : J → ℕ

instance : Preorder (Store I J) where
  le x y := x.mode = y.mode ∧ x.fill ≤ y.fill
  le_refl _ := ⟨rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem extract (f : ℕ → J → ℕ) (s : Finset J) :
    ∃ g : ℕ ↪o ℕ, ∀ i j, i ≤ j → ∀ k ∈ s, f (g i) k ≤ f (g j) k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨(OrderIso.refl _).toOrderEmbedding,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨g,hg⟩ := ih
    haveI : WellQuasiOrderedLE ℕ := wellQuasiOrderedLE_iff_wellFoundedLT.mpr inferInstance
    obtain ⟨w,hw⟩ := wellQuasiOrdered_le.exists_monotone_subseq (fun i => f (g i) k)
    refine ⟨w.trans g,fun i j hij l hl => ?_⟩
    rcases mem_insert.mp hl with rfl|hs
    · exact hw _ _ hij
    exact hg _ _ (w.monotone hij) _ hs

instance [Finite I] [Fintype J] : WellQuasiOrderedLE (Store I J) where
  wqo f := by
    obtain ⟨g,hg⟩ := extract (fun i => (f i).fill) (univ : Finset J)
    obtain ⟨m,n,hm,he⟩ := (Finite.wellQuasiOrdered (Eq (α:=I))) (fun i => (f (g i)).mode)
    exact ⟨g m,g n,g.strictMono hm,he,fun k => hg _ _ hm.le k (mem_univ _)⟩

def deep (F : Next X W) : ℕ → X → Prop
  | 0, _ => True
  | n+1, x => ∃ y, link F x y ∧ deep F n y

variable {F : Next X W} {x y : X}

theorem truncate {m n : ℕ} (hm : m ≤ n) (h : deep F n x) : deep F m x := by
  induction m generalizing n x with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y,hy,hh⟩ := h
      exact ⟨y,hy,ih (Nat.le_of_succ_le_succ hm) hh⟩

theorem arbitrarily {A : Set X} (ha : A.Finite) (h : ∀ n, ∃ z ∈ A, deep F n z) :
    ∃ z ∈ A, ∀ n, deep F n z := by
  by_contra! h'
  have he (z : A) : ∀ᶠ n in atTop, ¬deep F n z.val := by
    obtain ⟨m,hm⟩ := h' z.val z.property
    filter_upwards [eventually_ge_atTop m] with n hn
    exact fun hh => hm (truncate hn hh)
  haveI : Finite A := ha
  obtain ⟨n,hn⟩ := (eventually_all.mpr he).exists
  obtain ⟨z,hz,hz'⟩ := h n
  exact hn ⟨z,hz⟩ hz'

theorem branch [Finite W] (h : ∀ n, deep F n x) :
    ∃ z : ℕ → X, z 0 = x ∧ ∀ n, link F (z n) (z (n+1)) := by
  let T := {y // ∀ n, deep F n y}
  have step (y : T) : ∃ z : T, link F y.val z.val := by
    have hf : {z | link F y.val z}.Finite :=
      (Set.finite_range (F y.val)).preimage (f:=some) (fun _ _ _ _ h => Option.some.inj h)
    obtain ⟨z,hz,hz'⟩ := arbitrarily hf (fun n => y.property (n+1))
    exact ⟨⟨z,hz'⟩,hz⟩
  choose g hg using step
  let x₀ : T := ⟨x,h⟩
  refine ⟨fun n => (g^[n] x₀).val,rfl,fun n => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hg _

theorem prefix_reach {z : ℕ → X} (hz : ∀ n, link F (z n) (z (n+1))) (n : ℕ) :
    arrive F (z 0) (z n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (hz _)

variable [Fintype W] {p : W → ℝ}

theorem positive_depth (hp : ∀ w, 0 < p w) (n : ℕ) :
    0 < expand p F 1 n x ↔ deep F n x := by
  induction n generalizing x with
  | zero => simp [expand,deep]
  | succ n ih =>
    rw [expand_pos hp zero_le_one]
    simp only [ih,deep,link]
    exact ⟨fun ⟨w,y,he,hy⟩ => ⟨y,⟨w,he⟩,hy⟩,fun ⟨y,⟨w,he⟩,hy⟩ => ⟨w,y,he,hy⟩⟩

theorem positive_trace (hp : ∀ w, 0 < p w) {z : ℕ → X}
    (hz : ∀ k, link F (z k) (z (k+1))) (m n : ℕ) (D : X → Prop) (hd : D (z (m+n))) :
    0 < expand p F (test D) n (z m) := by
  induction n generalizing m with
  | zero => simp only [Nat.add_zero] at hd; simp [expand,test,hd]
  | succ n ih =>
    obtain ⟨w,hw⟩ := hz m
    exact (expand_pos hp (test_nonneg _) _ _).mpr ⟨w,_,hw,ih (m+1) (by rwa [show m+1+n=m+n.succ by omega])⟩

end RenewableSelfRevision.Supply
