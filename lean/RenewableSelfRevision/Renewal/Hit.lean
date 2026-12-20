import RenewableSelfRevision.Renewal.Series
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Post-launch first hit. Q carries unresolved histories and j gives successful
first exits into a fixed target. Unmarked exits or failures are killed.
Alternatively Q can include unmarked returns when the task permits retries.
The calculation does not assume invertibility of I-Q.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Renewal.Hit
open Filter Topology
variable {S : Type} [Fintype S] {Q : S → S → ℝ} {j : S → ℝ}

def byTime (Q : S → S → ℝ) (j : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n+1, x => j x + ∑ y, Q x y * byTime Q j n y

/-- Exit after exactly n unresolved steps. -/
def flux (Q : S → S → ℝ) (j : S → ℝ) : ℕ → S → ℝ
  | 0, x => j x
  | n+1, x => ∑ y, Q x y * flux Q j n y

def eventual (Q : S → S → ℝ) (j : S → ℝ) (x : S) := ⨆ n, byTime Q j n x

theorem finite_flux (Q : S → S → ℝ) (j : S → ℝ) (n : ℕ) (x : S) :
    byTime Q j n x = ∑ k ∈ Finset.range n, flux Q j k x := by
  induction n generalizing x with
  | zero => simp [byTime]
  | succ n ih =>
    rw [byTime, Finset.sum_range_succ', add_comm _ (flux Q j 0 x)]
    simp only [ih, Finset.mul_sum, flux]
    rw [Finset.sum_comm]

theorem flux_nonneg (hq : ∀ x y, 0 ≤ Q x y) (hj : ∀ x, 0 ≤ j x) (n : ℕ) (x : S) :
    0 ≤ flux Q j n x := by
  induction n generalizing x with
  | zero => exact hj x
  | succ n ih => exact Finset.sum_nonneg fun y _ => mul_nonneg (hq x y) (ih y)

theorem byTime_mono (hq : ∀ x y, 0 ≤ Q x y) (hj : ∀ x, 0 ≤ j x) (x : S) :
    Monotone (fun n => byTime Q j n x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [finite_flux, finite_flux, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (flux_nonneg hq hj n x)

theorem finite_budget (hq : ∀ x y, 0 ≤ Q x y) (hs : ∀ x, j x + ∑ y, Q x y ≤ 1)
    (n : ℕ) (x : S) : byTime Q j n x + tailWeight Q n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [byTime, tailWeight]
  | succ n ih =>
    rw [byTime, tailWeight, add_assoc, ← Finset.sum_add_distrib]
    apply le_trans _ (hs x)
    refine add_le_add_left (Finset.sum_le_sum fun y _ => ?_) _
    rw [← mul_add]
    exact mul_le_of_le_one_right (hq x y) (ih y)

theorem finite_cap (hq : ∀ x y, 0 ≤ Q x y) (hs : ∀ x, j x + ∑ y, Q x y ≤ 1)
    (n : ℕ) (x : S) : byTime Q j n x ≤ 1 :=
  (le_add_of_nonneg_right (tail_nonneg hq n x)).trans (finite_budget hq hs n x)

theorem limit (hq : ∀ x y, 0 ≤ Q x y) (hj : ∀ x, 0 ≤ j x)
    (hs : ∀ x, j x + ∑ y, Q x y ≤ 1) (x : S) :
    Tendsto (fun n => byTime Q j n x) atTop (𝓝 (eventual Q j x)) := by
  apply tendsto_atTop_ciSup (byTime_mono hq hj x)
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact finite_cap hq hs n x

theorem flux_series (hq : ∀ x y, 0 ≤ Q x y) (hj : ∀ x, 0 ≤ j x)
    (hs : ∀ x, j x + ∑ y, Q x y ≤ 1) (x : S) :
    HasSum (fun n => flux Q j n x) (eventual Q j x) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => flux_nonneg hq hj n x) _).mpr
  simp only [← finite_flux]
  exact limit hq hj hs x

theorem fixed_point (hq : ∀ x y, 0 ≤ Q x y) (hj : ∀ x, 0 ≤ j x)
    (hs : ∀ x, j x + ∑ y, Q x y ≤ 1) (x : S) :
    eventual Q j x = j x + ∑ y, Q x y * eventual Q j y := by
  have h := (limit hq hj hs x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h (tendsto_const_nhds.add
    (tendsto_finset_sum _ (fun y _ => (limit hq hj hs y).const_mul (Q x y))))

theorem least (hq : ∀ x y, 0 ≤ Q x y) (u : S → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hs : ∀ x, j x + ∑ y, Q x y * u y ≤ u x) (x : S) : eventual Q j x ≤ u x := by
  apply ciSup_le
  intro n
  induction n generalizing x with
  | zero => exact hu x
  | succ n ih =>
    rw [byTime]
    exact le_trans (add_le_add_left (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih y) (hq x y)) _) (hs x)

theorem truncation (hq : ∀ x y, 0 ≤ Q x y) (hj : ∀ x, 0 ≤ j x)
    (hs : ∀ x, j x + ∑ y, Q x y ≤ 1) (n : ℕ) (x : S) :
    eventual Q j x - byTime Q j n x ≤ tailWeight Q n x := by
  induction n generalizing x with
  | zero =>
    rw [byTime, tailWeight, sub_zero]
    exact le_of_tendsto' (limit hq hj hs x) fun n => finite_cap hq hs n x
  | succ n ih =>
    rw [fixed_point hq hj hs x, byTime, tailWeight, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro y _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (ih y) (hq x y)

end RenewableSelfRevision.Renewal.Hit
