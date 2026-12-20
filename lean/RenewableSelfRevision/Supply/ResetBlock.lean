import RenewableSelfRevision.Supply.Scaling

/-! A reset is an actual edge, followed by insertion of its specified
entrance. N keeps exactly the surviving nonreset outcomes. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {S T H : Type*}

def positive (M : Matrix S T ℝ) := ∀ i j, 0 ≤ M i j

theorem positive.mul [Fintype T] {A : Matrix S T ℝ} {B : Matrix T H ℝ}
    (ha : positive A) (hb : positive B) : positive (A*B) :=
  fun i j => sum_nonneg fun k _ => mul_nonneg (ha i k) (hb k j)

theorem positive.vec [Fintype T] {A : Matrix S T ℝ} (ha : positive A) {v : T → ℝ}
    (hv : 0 ≤ v) : 0 ≤ A *ᵥ v :=
  fun i => sum_nonneg fun k _ => mul_nonneg (ha i k) (hv k)

theorem positive.compare [Fintype T] {A : Matrix S T ℝ} (ha : positive A) {v w : T → ℝ}
    (hv : v ≤ w) : A *ᵥ v ≤ A *ᵥ w :=
  fun i => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hv k) (ha i k)

structure Reset (S T : Type*) where
  N : Matrix S S ℝ
  U : Matrix S T ℝ
  V : Matrix T S ℝ
  hn : positive N
  hu : positive U
  hv : positive V

namespace Reset
variable (R : Reset S T)

def price (z : ℝ) (hz : 0 ≤ z) : Reset S T :=
  ⟨z • R.N,z • R.U,R.V,scaled R.hn hz,fun i j => mul_nonneg hz (R.hu i j),R.hv⟩

variable [Fintype S] [Fintype T]

def matrix := R.N + R.U * R.V

def packet : ℕ → Matrix S T ℝ
  | 0 => 0
  | n+1 => R.U + R.N * packet n

def poly (n : ℕ) := R.V * R.packet n

omit [Fintype S] in
theorem nn : NN R.matrix := fun i j => add_nonneg (R.hn i j) (R.hu.mul R.hv i j)

theorem floor : rho R.N ≤ rho R.matrix :=
  monotone R.hn fun i j => le_add_of_nonneg_right (R.hu.mul R.hv i j)

omit [Fintype T] in
theorem packet_nn (n : ℕ) : positive (R.packet n) := by
  induction n with
  | zero => exact fun _ _ => le_rfl
  | succ n ih => exact fun i j => add_nonneg (R.hu i j) (R.hn.mul ih i j)

omit [Fintype T] in
theorem poly_nn (n : ℕ) : NN (R.poly n) := R.hv.mul (R.packet_nn n)

omit [Fintype S] in
theorem price_eq (z : ℝ) (hz : 0 ≤ z) :
    (R.price z hz).matrix = z • R.matrix := by
  simp [price,matrix,smul_add]

theorem priced (z : ℝ) (hz : 0 ≤ z) :
    rho (R.price z hz).matrix = z * rho R.matrix ∧ rho (R.price z hz).N = z * rho R.N :=
  ⟨by rw [R.price_eq,scales R.nn hz],scales R.hn hz⟩

omit [Fintype T] in
theorem sum (n : ℕ) : R.packet n = ∑ k ∈ range n, R.N^k * R.U := by
  induction n with
  | zero => simp [packet]
  | succ n ih =>
    rw [packet,ih,Matrix.mul_sum,sum_range_succ']
    simp [pow_succ',Matrix.mul_assoc,add_comm]

def first (k : ℕ) := R.V * R.N^k * R.U

omit [Fintype T] in
theorem first_nn (k : ℕ) : NN (R.first k) := (R.hv.mul (pow_nn R.hn k)).mul R.hu

omit [Fintype T] in
theorem polynomial (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    (R.price z hz).poly n = ∑ k ∈ range n, z^(k+1) • R.first k := by
  rw [poly,Reset.sum,Matrix.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [price,first,smul_pow,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ',Matrix.mul_assoc]

end Reset
end RenewableSelfRevision.Supply
