import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
For a fixed finite endpoint space and nonnegative real weights,
the mass of consecutive marked handoffs is positive at all finite
lengths exactly when a cycle of positive entries is accessible.
Failed attempts need not be materialised or renormalised.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Renewal
variable {S : Type} [Fintype S]

def tailWeight (K : S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 1
  | n+1, x => ∑ y, K x y * tailWeight K n y

def mass (μ : S → ℝ) (K : S → S → ℝ) (n : ℕ) : ℝ :=
  ∑ x, μ x * tailWeight K n x

/-- Only indices up to and including j of v occur in the witness. -/
def accessibleCycle (μ : S → ℝ) (K : S → S → ℝ) : Prop :=
  ∃ (v : ℕ → S) (i j : ℕ), i < j ∧ v i = v j ∧ 0 < μ (v 0) ∧
    ∀ k < j, 0 < K (v k) (v (k + 1))

theorem tail_nonneg {K : S → S → ℝ} (hK : ∀ x y, 0 ≤ K x y) (n : ℕ) (x : S) :
    0 ≤ tailWeight K n x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [tailWeight]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hK x y) (ih y)

theorem weighted_pos {f g : S → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 < ∑ x, f x * g x ↔ ∃ x, 0 < f x ∧ 0 < g x := by
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => mul_nonneg (hf x) (hg x))]
  constructor
  · rintro ⟨x, _, h⟩
    exact ⟨x, (mul_pos_iff.mp h).resolve_right (fun k => (not_lt_of_ge (hf x)) k.1)⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, Finset.mem_univ _, mul_pos hx hy⟩

theorem tail_step {K : S → S → ℝ} (hK : ∀ x y, 0 ≤ K x y) (n : ℕ) (x : S) :
    0 < tailWeight K (n + 1) x ↔ ∃ y, 0 < K x y ∧ 0 < tailWeight K n y := by
  rw [tailWeight]
  exact weighted_pos (hK x) (tail_nonneg hK n)

theorem tail_path {K : S → S → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (n : ℕ) (x : S) :
    0 < tailWeight K n x ↔
      ∃ v : ℕ → S, v 0 = x ∧ ∀ k < n, 0 < K (v k) (v (k+1)) := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro _
      exact ⟨fun _ => x, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    · intro _
      exact zero_lt_one
  | succ n ih =>
    rw [tail_step hK]
    constructor
    · rintro ⟨y, hxy, hy⟩
      obtain ⟨v, h0, h⟩ := (ih y).mp hy
      refine ⟨(fun k => Nat.casesOn (motive := fun _ => S) k x v), rfl, ?_⟩
      intro k hk
      cases k with
      | zero =>
        change 0 < K x (v 0)
        exact h0.symm ▸ hxy
      | succ k => exact h k (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨v, h0, h⟩
      subst x
      exact ⟨v 1, h 0 (Nat.zero_lt_succ n),
        (ih (v 1)).mpr ⟨fun k => v (k+1), rfl, fun k hk => h (k+1) (Nat.succ_lt_succ hk)⟩⟩

theorem mass_pos_iff {μ : S → ℝ} {K : S → S → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hK : ∀ x y, 0 ≤ K x y) (n : ℕ) :
    0 < mass μ K n ↔ ∃ v : ℕ → S, 0 < μ (v 0) ∧ ∀ k < n, 0 < K (v k) (v (k+1)) := by
  rw [mass, weighted_pos hμ (tail_nonneg hK n)]
  constructor
  · rintro ⟨x, hm, ht⟩
    obtain ⟨v, h0, h⟩ := (tail_path hK n x).mp ht
    subst x
    exact ⟨v, hm, h⟩
  · rintro ⟨v, h0, h⟩
    exact ⟨v 0, h0, (tail_path hK n (v 0)).mpr ⟨v, rfl, h⟩⟩

theorem path_repeats (v : ℕ → S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ v i = v j := by
  by_contra hn
  let f : Fin (Fintype.card S + 1) → S := fun k => v k.val
  have inj : Function.Injective f := by
    intro i j hij
    change v i.val = v j.val at hij
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact False.elim (hn ⟨i.val, j.val, h, Nat.le_of_lt_succ j.isLt, hij⟩)
    · exact Fin.ext h
    · exact False.elim (hn ⟨j.val, i.val, h, Nat.le_of_lt_succ i.isLt, hij.symm⟩)
  have impossible := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at impossible
  exact (Nat.not_succ_le_self _) impossible

theorem cycle_of_mass_card {μ : S → ℝ} {K : S → S → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hK : ∀ x y, 0 ≤ K x y) (hm : 0 < mass μ K (Fintype.card S)) :
    accessibleCycle μ K := by
  obtain ⟨v, h0, h⟩ := (mass_pos_iff hμ hK _).mp hm
  obtain ⟨i, j, hij, hj, he⟩ := path_repeats v
  exact ⟨v, i, j, hij, he, h0, fun k hk => h k (Nat.lt_of_lt_of_le hk hj)⟩

theorem all_mass_of_cycle {μ : S → ℝ} {K : S → S → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hK : ∀ x y, 0 ≤ K x y) (cycle : accessibleCycle μ K) :
    ∀ n, 0 < mass μ K n := by
  obtain ⟨v, i, j, hij, he, h0, h⟩ := cycle
  have recur : ∀ n k, k < j → 0 < tailWeight K n (v k) := by
    intro n
    induction n with
    | zero => exact fun _ _ => zero_lt_one
    | succ n ih =>
      intro k hk
      apply (tail_step hK n (v k)).mpr
      refine ⟨v (k+1), h k hk, ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hl | hl
      · exact ih (k+1) hl
      · change k + 1 = j at hl
        rw [hl, ← he]
        exact ih i hij
  intro n
  exact (weighted_pos hμ (tail_nonneg hK n)).mpr
    ⟨v 0, h0, recur n 0 (Nat.lt_of_le_of_lt (Nat.zero_le i) hij)⟩

theorem arbitrarily_many_iff_cycle {μ : S → ℝ} {K : S → S → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) :
    (∀ n, 0 < mass μ K n) ↔ accessibleCycle μ K := by
  exact ⟨fun h => cycle_of_mass_card hμ hK (h _), all_mass_of_cycle hμ hK⟩

theorem arbitrarily_many_iff_card {μ : S → ℝ} {K : S → S → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) :
    (∀ n, 0 < mass μ K n) ↔ 0 < mass μ K (Fintype.card S) := by
  exact ⟨fun h => h _, fun h => all_mass_of_cycle hμ hK (cycle_of_mass_card hμ hK h)⟩

end RenewableSelfRevision.Renewal
