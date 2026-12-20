import RenewableSelfRevision.Perron.Simple

/-! Ordinary matrices and row-wise sums over parallel labels. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Finset
open scoped ENNReal
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

def matrix (P : Block S A) : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ a, if P.dest i a = j then P.p i a else 0

variable (P : Block S A)

theorem matrix_op : P.matrix.toLin' = P.op := by
  apply LinearMap.ext
  intro x
  funext i
  rw [Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
  simp only [matrix,Matrix.of_apply,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [op_apply]

theorem matrix_complex : (P.matrix.map Complex.ofReal).toLin' = P.complexOp := by
  apply LinearMap.ext
  intro x
  funext i
  rw [Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
  simp only [Matrix.map_apply,matrix,Matrix.of_apply,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [complexOp_apply]

namespace Eigen
variable {P : Block S A} (e : P.Eigen)

def ell (o j : S) : ℝ := e.law.weight o j / e.v j

omit [DecidableEq S] in
theorem ell_pos (o j : S) : 0 < e.ell o j :=
  div_pos (e.law.weight_pos o j) (e.positive j)

omit [DecidableEq S] in
theorem stationary_eq (o j : S) : e.law.weight o j = e.ell o j * e.v j :=
  (div_mul_cancel₀ _ (e.positive j).ne').symm

omit [DecidableEq S] in
theorem ell_v (o : S) : e.ell o ⬝ᵥ e.v = 1 :=
  (e.left_apply o e.v).symm.trans (e.left_normalized o)

theorem matrix_right : P.matrix.mulVec e.v = e.root • e.v := by
  rw [← Matrix.toLin'_apply,P.matrix_op]
  exact funext e.row

theorem matrix_left (o : S) : Matrix.vecMul (e.ell o) P.matrix = e.root • e.ell o := by
  funext j
  have h := e.left_op o (Pi.single j 1)
  rw [left_apply,left_apply,← P.matrix_op,Matrix.toLin'_apply,Matrix.mulVec_single_one] at h
  simp [Pi.single_apply] at h
  exact h

theorem matrix_simple (o : S) : P.matrix.charpoly.rootMultiplicity e.root = 1 := by
  rw [← Matrix.charpoly_toLin',P.matrix_op]
  exact e.simple o

theorem matrix_radius (o : S) :
    spectralRadius ℂ (P.matrix.map Complex.ofReal) = ENNReal.ofReal e.root := by
  have h := e.spectral_radius o
  rw [← P.matrix_complex,spectralRadius,Matrix.spectrum_toLin'] at h
  exact h

end Eigen

/-- The extra liveness hypothesis rules out just the zero singleton among
nonempty irreducible matrices with reflexive reachability. -/
def ofMatrix (M : Matrix S S ℝ) (nn : ∀ i j, 0 ≤ M i j)
    (live : ∀ i, ∃ j, 0 < M i j)
    (reach : ∀ i j, Relation.ReflTransGen (fun k l => 0 < M k l) i j) :
    Block S S where
  dest := fun _ j => j
  p := M
  nn := nn
  live := live
  reach := by simpa using reach

theorem ofMatrix_matrix (M : Matrix S S ℝ) (nn : ∀ i j, 0 ≤ M i j)
    (live : ∀ i, ∃ j, 0 < M i j)
    (reach : ∀ i j, Relation.ReflTransGen (fun k l => 0 < M k l) i j) :
    (ofMatrix M nn live reach).matrix = M := by
  ext i j
  simp [ofMatrix,matrix]

theorem perron_frobenius [Nonempty S] (M : Matrix S S ℝ) (nn : ∀ i j, 0 ≤ M i j)
    (live : ∀ i, ∃ j, 0 < M i j)
    (reach : ∀ i j, Relation.ReflTransGen (fun k l => 0 < M k l) i j) :
    ∃ (r : ℝ) (h l : S → ℝ), 0 < r ∧ (∀ i, 0 < h i) ∧ (∀ i, 0 < l i) ∧
      M.mulVec h = r • h ∧ Matrix.vecMul l M = r • l ∧ l ⬝ᵥ h = 1 ∧
      M.charpoly.rootMultiplicity r = 1 ∧
      spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal r := by
  obtain ⟨o⟩ := ‹Nonempty S›
  let e := (ofMatrix M nn live reach).eigen
  refine ⟨e.root,e.v,e.ell o,e.pos,e.positive,e.ell_pos o,?_,?_,e.ell_v o,?_,?_⟩
  · simpa only [ofMatrix_matrix] using e.matrix_right
  · simpa only [ofMatrix_matrix] using e.matrix_left o
  · simpa only [ofMatrix_matrix] using e.matrix_simple o
  · simpa only [ofMatrix_matrix] using e.matrix_radius o

end RenewableSelfRevision.Perron.Block
