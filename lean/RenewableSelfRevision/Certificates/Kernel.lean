import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Symmetric nonnegative kernels on a finite set. The estimates hold without
a row-sum constraint, in particular for substochastic kernels. No claimed
eigenvalue, irreducibility or spectral gap is used.
-/
noncomputable section
namespace RenewableSelfRevision.Certificates
open Finset
open scoped Classical
variable {ι : Type*}

def applyK (S : Finset ι) (K : ι → ι → ℝ) (v : ι → ℝ) (i : ι) :=
  ∑ j ∈ S, K i j * v j

def advance (S : Finset ι) (K : ι → ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, v => v
  | n+1, v => applyK S K (advance S K n v)

def point (o i : ι) : ℝ := if o = i then 1 else 0

def sqNorm (S : Finset ι) (v : ι → ℝ) := ∑ i ∈ S, (v i)^2

def alpha (v : ι → ℝ) (o : ι) (c : ℝ) := v o / c
def beta (S : Finset ι) (v : ι → ℝ) (o : ι) := (v o)^2 / sqNorm S v

variable {S : Finset ι} {K : ι → ι → ℝ} {o : ι} {v : ι → ℝ} {l u c : ℝ}

theorem sqNorm_pos (ho : o ∈ S) (hv : 0 < v o) : 0 < sqNorm S v :=
  sum_pos' (fun _ _ => sq_nonneg _) ⟨o, ho, sq_pos_of_pos hv⟩

theorem beta_pos (ho : o ∈ S) (hv : 0 < v o) : 0 < beta S v o :=
  div_pos (sq_pos_of_pos hv) (sqNorm_pos ho hv)

theorem advance_add (S : Finset ι) (K : ι → ι → ℝ) (m n : ℕ) (g : ι → ℝ) :
    advance S K (m+n) g = advance S K m (advance S K n g) := by
  induction m with
  | zero => simp [advance]
  | succ m ih => rw [Nat.succ_add, advance, ih, advance]

theorem adjoint_step (hs : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i) (f g : ι → ℝ) :
    (∑ i ∈ S, f i * applyK S K g i) = ∑ i ∈ S, applyK S K f i * g i := by
  simp only [applyK, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hs i hi j hj]; ring

theorem adjoint (hs : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i) (n : ℕ) (f g : ι → ℝ) :
    (∑ i ∈ S, f i * advance S K n g i) = ∑ i ∈ S, advance S K n f i * g i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : advance S K n (applyK S K f) = advance S K (n+1) f :=
      (advance_add S K n 1 f).symm
    calc
      _ = ∑ i ∈ S, applyK S K f i * advance S K n g i :=
        adjoint_step hs f (advance S K n g)
      _ = _ := by rw [ih, e]

theorem point_eval (ho : o ∈ S) (f : ι → ℝ) :
    (∑ i ∈ S, point o i * f i) = f o := by
  simp [point, ite_mul, ho]

theorem even_return (ho : o ∈ S) (hs : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i) (m : ℕ) :
    advance S K (m+m) (point o) o = sqNorm S (advance S K m (point o)) := by
  rw [advance_add, ← point_eval ho (advance S K m (advance S K m (point o))), adjoint hs]
  simp [sqNorm, sq]

theorem advance_lower (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hl : 0 ≤ l) (hv : ∀ i ∈ S, l * v i ≤ applyK S K v i) (n : ℕ) :
    ∀ i ∈ S, l^n * v i ≤ advance S K n v i := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    intro i hi
    rw [advance, pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (hv i hi) (pow_nonneg hl _)) ?_
    unfold applyK
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih j hj) (hn i hi j hj)

theorem total_upper (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hu : 0 ≤ u) (hv : ∀ i ∈ S, applyK S K v i ≤ u * v i)
    (hc : 0 < c) (hb : ∀ i ∈ S, c ≤ v i) (n : ℕ) :
    ∀ i ∈ S, advance S K n (fun _ => 1) i ≤ alpha v i c * u^n := by
  induction n with
  | zero =>
    intro i hi
    simpa [advance, alpha] using (one_le_div hc).mpr (hb i hi)
  | succ n ih =>
    intro i hi
    rw [advance]
    calc
      _ ≤ ∑ j ∈ S, K i j * (alpha v j c * u^n) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ih j hj) (hn i hi j hj)
      _ = applyK S K v i * (u^n / c) := by
        unfold applyK alpha
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ (u * v i) * (u^n / c) :=
        mul_le_mul_of_nonneg_right (hv i hi) (by positivity)
      _ = _ := by unfold alpha; ring

theorem return_lower (ho : o ∈ S) (hs : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j) (hl : 0 ≤ l) (hp : 0 < v o)
    (hv : ∀ i ∈ S, l * v i ≤ applyK S K v i) (m : ℕ) :
    beta S v o * l^(m+m) ≤ advance S K (m+m) (point o) o := by
  have E : advance S K m v o = ∑ i ∈ S, advance S K m (point o) i * v i := by
    rw [← adjoint hs, point_eval ho]
  have low := advance_lower hn hl hv m o ho
  rw [E] at low
  have cs := (pow_le_pow_left₀ (by positivity) low 2).trans
    (sum_mul_sq_le_sq_mul_sq S (advance S K m (point o)) v)
  rw [even_return ho hs, beta, div_mul_eq_mul_div, div_le_iff₀ (sqNorm_pos ho hp)]
  rw [pow_add]
  exact le_trans (by ring_nf; exact le_rfl : v o ^ 2 * (l ^ m * l ^ m) ≤ (l^m * v o)^2) cs

end RenewableSelfRevision.Certificates
