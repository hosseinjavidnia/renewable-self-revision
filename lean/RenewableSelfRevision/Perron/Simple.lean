import RenewableSelfRevision.Perron.Normalize
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Finset Module
open scoped ENNReal NNReal
variable {S A : Type*} [Fintype A] [Fintype S] {P : Block S A}

namespace Eigen
variable (e : P.Eigen) (o : S)
include o

theorem scalar_of_eigen {x : S → ℝ} (h : P.slack e.root x = 0) :
    ∃ c : ℝ, x = c • e.v := by
  have he : P.op x = e.root • x := sub_eq_zero.mp h
  have ha := e.conjugate x
  rw [he, map_smul] at ha
  have hc : e.law.avg (e.ratio x) = e.ratio x := by
    funext j
    exact mul_left_cancel₀ e.pos.ne' (congrFun ha.symm j)
  obtain ⟨i,_,hi⟩ := exists_min_image univ (e.ratio x) ⟨o,mem_univ _⟩
  have hconst := e.law.propagate_min (m := e.ratio x i) (fun j => hi j (mem_univ _))
    (fun j => (congrFun hc j).le) (i := i) rfl
  refine ⟨e.ratio x i, ?_⟩
  funext j
  exact (div_eq_iff (e.positive j).ne').mp (hconst j)

theorem scalar_of_generalized (n : ℕ) {x : S → ℝ} (h : (P.slack e.root ^ n) x = 0) :
    ∃ c : ℝ, x = c • e.v := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at h
    exact ⟨0, by rw [h,zero_smul]⟩
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at h
    obtain ⟨c,hc⟩ := ih h
    have hz := congrArg (e.left o) hc
    rw [slack, LinearMap.sub_apply, map_sub, left_op, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, map_smul, left_normalized, smul_eq_mul, smul_eq_mul, mul_one, sub_self] at hz
    rw [← hz, zero_smul] at hc
    exact e.scalar_of_eigen o hc

theorem maximal_eq :
    End.maxGenEigenspace P.op e.root = Submodule.span ℝ {e.v} := by
  ext x
  rw [Module.End.mem_maxGenEigenspace, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨a,ha⟩ := e.scalar_of_generalized o n hn
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,rfl⟩
    have hv : P.op e.v = e.root • e.v := funext e.row
    exact ⟨1, by simp [hv]⟩

theorem simple : P.op.charpoly.rootMultiplicity e.root = 1 := by
  have hn : e.v ≠ 0 := fun h => (e.positive o).ne' (congrFun h o)
  rw [← LinearMap.finrank_maxGenEigenspace_eq, e.maximal_eq o]
  exact finrank_span_singleton hn

end Eigen

/-- Scalar extension over the same list of weighted edges. -/
def complexOp (P : Block S A) : (S → ℂ) →ₗ[ℂ] (S → ℂ) where
  toFun x i := ∑ a, (P.p i a : ℂ) * x (P.dest i a)
  map_add' x y := by funext i; simp [mul_add, sum_add_distrib]
  map_smul' c x := by funext i; simp [mul_sum, mul_left_comm]

omit [Fintype S] in
theorem complexOp_apply (x : S → ℂ) (i : S) :
    P.complexOp x i = ∑ a, (P.p i a : ℂ) * x (P.dest i a) := rfl

namespace Eigen
variable (e : P.Eigen)

theorem spectrum_bound {z : ℂ} (hz : z ∈ spectrum ℂ P.complexOp) : ‖z‖ ≤ e.root := by
  obtain ⟨x, hx, hn⟩ := (End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let y := fun i => ‖x i‖
  have hy : 0 ≤ y := fun _ => norm_nonneg _
  have sub : ‖z‖ • y ≤ P.op y := by
    intro i
    change ‖z‖ * ‖x i‖ ≤ _
    have hi := congrFun (End.mem_eigenspace_iff.mp hx) i
    change P.complexOp x i = z * x i at hi
    rw [← norm_mul, ← hi, complexOp_apply, op_apply]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro a _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nn i a)]
  have hb := e.left_mono j sub
  rw [e.left_op, map_smul, smul_eq_mul] at hb
  exact (mul_le_mul_iff_left₀ (e.left_positive j hy j (norm_pos_iff.mpr hj))).mp hb

omit [Fintype S] in
theorem complex_eigen (o : S) : (e.root : ℂ) ∈ spectrum ℂ P.complexOp := by
  let x := fun i => (e.v i : ℂ)
  apply End.HasEigenvalue.mem_spectrum
  apply End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · funext i
    rw [complexOp_apply, Pi.smul_apply, smul_eq_mul]
    simpa [x, op_apply] using congrArg Complex.ofReal (e.row i)
  · intro h
    have he := congrFun h o
    simp [x, (e.positive o).ne'] at he

theorem spectral_radius (o : S) :
    spectralRadius ℂ P.complexOp = ENNReal.ofReal e.root := by
  rw [spectralRadius]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal (e.spectrum_bound hz)
  · refine le_iSup₂_of_le (e.root : ℂ) (e.complex_eigen o) ?_
    rw [ENNReal.coe_nnreal_eq]
    simp [Real.norm_eq_abs, abs_of_pos e.pos]
end Eigen
end RenewableSelfRevision.Perron.Block
