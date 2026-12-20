import RenewableSelfRevision.Supply.Truncation
import RenewableSelfRevision.Supply.Exponent

/-! Derive the first-reset comparison and finite exact fits from
one-period physical replay, at all accessible entrances. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X W T : Type} [Preorder X] [Fintype W] [Fintype T]

structure Restart (D : Design X W) (p : W → ℝ) (T : Type) [Fintype T] where
  pos : ∀ w, 0 < p w
  pay : X → T → ℝ
  valid : ∀ x j, 0 ≤ pay x j
  launch : T → X
  entry : ∀ M, T → Option (D.bin M).S
  charge : ∀ M, Matrix (D.bin M).S T ℝ
  nonnegative : ∀ M, positive (charge M)
  upper : ∀ M i x, (D.bin M).state i ≤ x → ∀ j, charge M i j ≤ pay x j
  lower : ∀ x j, ∀ᶠ M in atTop, ∀ i, x ≤ (D.bin M).state i → pay x j ≤ charge M i j
  dominates : ∀ M j i, entry M j = some i → (D.bin M).state i ≤ launch j
  accessible : ∀ j, ∀ᶠ M in atTop, ∃ i, entry M j = some i ∧ launch j ≤ (D.bin M).state i
  proper : ∀ M i, (D.matrix p M *ᵥ 1) i + (charge M *ᵥ 1) i ≤ 1

namespace Restart
variable {D : Design X W} {p : W → ℝ} (A : Restart D p T)

def inject (M : ℕ) : Matrix T (D.bin M).S ℝ :=
  of fun i j => test (fun k => A.entry M i = some k) j

def scheme (M : ℕ) : Reset (D.bin M).S T :=
  ⟨D.matrix p M,A.charge M,A.inject M,kernel_nn A.pos _,A.nonnegative M,
    fun _ _ => test_nonneg _ _⟩

def event (k : ℕ) : Matrix T T ℝ :=
  of fun i j => expand p D.step (fun x => A.pay x j) k (A.launch i)

theorem inject_vec (M : ℕ) (v : (D.bin M).S → ℝ) (i : T) :
    (A.inject M *ᵥ v) i = value v (A.entry M i) := by
  simp only [inject,of_apply,test,mulVec,dotProduct]
  cases A.entry M i <;> simp [value,ite_mul]

theorem formula (M k : ℕ) (i j : T) :
    (A.scheme M).first k i j =
      value (expand p (D.bin M).move (fun s => A.charge M s j) k) (A.entry M i) := by
  rw [←kernel_power,←A.inject_vec]
  rw [Reset.first,Matrix.mul_assoc]
  rfl

theorem payable (i j : T) (k : ℕ) : 0 ≤ A.event k i j := by
  exact expand_nonneg A.pos (show 0 ≤ fun x => A.pay x j from fun _ => A.valid _ _) k _

theorem projection (M k : ℕ) (i j : T) : (A.scheme M).first k i j ≤ A.event k i j := by
  rw [A.formula]
  cases he : A.entry M i with
  | none => exact A.payable i j k
  | some s =>
    exact D.projection A.pos (fun x => A.pay x j) (fun _ => A.valid _ _)
      (fun r => A.charge M r j) (fun r x hx => A.upper M r x hx j) _ _ _ (A.dominates M i s he)

theorem equality (k : ℕ) : ∀ᶠ M in atTop, (A.scheme M).first k = A.event k := by
  have he (i j : T) : ∀ᶠ M in atTop, A.event k i j ≤ (A.scheme M).first k i j := by
    let g (M) (s) := A.charge M s j
    let f (x) := A.pay x j
    have big (x : X) (n : ℕ) : ∀ᶠ M in atTop, ∀ s, x ≤ (D.bin M).state s →
        expand p D.step f n x ≤ expand p (D.bin M).move (g M) n s := by
      induction n generalizing x with
      | zero => exact A.lower x j
      | succ n ih =>
        have hw (w : W) : ∀ᶠ M in atTop, ∀ s, x ≤ (D.bin M).state s →
            value (expand p D.step f n) (D.step x w) ≤
            value (expand p (D.bin M).move (g M) n) ((D.bin M).move s w) := by
          cases he : D.step x w with
          | none => exact Eventually.of_forall fun M _ _ =>
              value_nonneg (expand_nonneg A.pos (show 0 ≤ g M from fun _ => A.nonnegative _ _ _) _) _
          | some y =>
            filter_upwards [D.replay _ _ _ he,ih y] with M hr hb
            intro s hs
            obtain ⟨k,hk,hk'⟩ := hr s hs
            rw [hk]
            exact hb k hk'
        filter_upwards [eventually_all.mpr hw] with M hm
        exact fun s hs => sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hm w s hs) (A.pos w).le
    filter_upwards [A.accessible i,big (A.launch i) k] with M hm hh
    obtain ⟨s,hs,hs'⟩ := hm
    rw [A.formula,hs]
    exact hh s hs'
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with M hM
  exact Matrix.ext fun i j => le_antisymm (A.projection M k i j) (hM i j)

theorem admissible (M : ℕ) : rho (A.scheme M).matrix ≤ 1 := by
  refine sup (A.scheme M).nn (v:=1) (fun _ => one_pos) zero_le_one ?_
  have hi : A.inject M *ᵥ (1:(D.bin M).S → ℝ) ≤ 1 := by
    intro i
    rw [A.inject_vec]
    cases A.entry M i <;> simp [value]
  rw [Reset.matrix,Matrix.add_mulVec,←mulVec_mulVec,one_smul]
  exact fun i => (add_le_add_left ((A.nonnegative M).compare hi i) _).trans (A.proper M i)

def build : Family T :=
  { S := fun M => (D.bin M).S
    chart := A.scheme
    kernel := A.event
    below := A.projection
    fit := A.equality
    bound := A.admissible }

end Restart
end RenewableSelfRevision.Supply
