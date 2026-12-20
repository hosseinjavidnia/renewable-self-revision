import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open scoped RealInnerProductSpace
open Module
variable {E F W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def tr : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)

def gram (A : E →L[ℝ] F) := (ContinuousLinearMap.adjoint A).comp A

def frobSq (A : E →L[ℝ] F) := tr (gram A)

theorem gram_eval (A : E →L[ℝ] F) (x : E) : ⟪x, gram A x⟫ = ‖A x‖^2 := by
  rw [gram,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

theorem frob_eq {ι : Type*} [Fintype ι] (A : E →L[ℝ] F) (b : OrthonormalBasis ι ℝ E) :
    frobSq A = ∑ i, ‖A (b i)‖^2 := by
  change LinearMap.trace ℝ E (gram A).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact sum_congr rfl fun _ _ => gram_eval ..

theorem op_bound (A : E →L[ℝ] F) : ‖A‖ ≤ √(frobSq A) := by
  let b := stdOrthonormalBasis ℝ E
  have hn : 0 ≤ frobSq A := by rw [frob_eq A b];positivity
  refine A.opNorm_le_bound (sqrt_nonneg _) (fun x => ?_)
  have hh : ‖A x‖ ≤ ∑ i, |⟪b i,x⟫| * ‖A (b i)‖ := by
    conv_lhs => rw [← b.sum_repr x,map_sum]
    exact (norm_sum_le ..).trans_eq (sum_congr rfl fun _ _ => by
      rw [map_smul,norm_smul,Real.norm_eq_abs,b.repr_apply_apply])
  have he := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => |⟪b i,x⟫|) (fun i => ‖A (b i)‖)
  simp only [sq_abs,b.sum_sq_inner_right,←frob_eq A b] at he
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,sq_sqrt hn,mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans he

theorem entry_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : E →L[ℝ] F) (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ F)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ i j, |⟪c i,A (b j)⟫| ≤ δ) :
    ‖A‖ ≤ √((Fintype.card κ:ℝ)*Fintype.card ι)*δ := by
  refine (op_bound A).trans ?_
  have he : frobSq A ≤ ∑ _j : ι, ∑ _i : κ, δ^2 := by
    rw [frob_eq A b]
    refine sum_le_sum fun j _ => ?_
    rw [←c.sum_sq_inner_right (A (b j))]
    exact sum_le_sum fun i _ => by rw [←sq_abs];gcongr; exact h i j
  simp only [sum_const,card_univ,nsmul_eq_mul] at he
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  rw [← mul_assoc,mul_comm (Fintype.card ι:ℝ),sqrt_mul (by positivity),sqrt_sq hd]

def part (K : Submodule ℝ E) (D : E →L[ℝ] E) := tr (K.starProjection.comp D)

theorem part_eq (K : Submodule ℝ E) (D : E →L[ℝ] E) :
    part K D = ∑ i, ⟪((stdOrthonormalBasis ℝ K i):E), D (stdOrthonormalBasis ℝ K i)⟫ := by
  let B := K.orthogonalProjection.comp D
  change LinearMap.trace ℝ E (K.subtype.comp B.toLinearMap) = _
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ K)]
  exact sum_congr rfl fun i _ => Submodule.inner_orthogonalProjection_eq_of_mem_left _ _

theorem split_trace (K : Submodule ℝ E) (D : E →L[ℝ] E) :
    part K D + part Kᗮ D = tr D := by
  rw [part,part,←map_add]
  congr 1
  ext x
  exact Submodule.starProjection_add_starProjection_orthogonal _

theorem trace_projection (K : Submodule ℝ E) :
    tr K.starProjection = (finrank ℝ K:ℝ) := by
  change LinearMap.trace ℝ E (K.subtype.comp K.orthogonalProjection.toLinearMap) = _
  rw [LinearMap.trace_comp_comm']
  have hh : K.orthogonalProjection.toLinearMap.comp K.subtype = LinearMap.id := by
    ext x
    exact congrArg Subtype.val (K.orthogonalProjection_mem_subspace_eq_self x)
  rw [hh,LinearMap.trace_id]


theorem part_nonnegative (K : Submodule ℝ E) (A : E →L[ℝ] F) :
    0 ≤ part K (gram A) := by
  rw [part_eq]
  exact sum_nonneg fun _ _ => by rw [gram_eval];positivity

theorem part_bound (K : Submodule ℝ E) (D : E →L[ℝ] E) :
    part K D ≤ (finrank ℝ K:ℝ)*‖D‖ := by
  let b := stdOrthonormalBasis ℝ K
  rw [part_eq]
  refine (sum_le_sum (g:=fun _ => ‖D‖) fun i _ => ?_).trans_eq (by simp)
  have he : ‖(b i:E)‖ = 1 := b.norm_eq_one i
  exact (real_inner_le_norm (b i:E) _).trans (by rw [he,one_mul];simpa [he] using
    (D.le_opNorm (b i:E)))

theorem ker_part (A R : E →L[ℝ] F) (B : E →L[ℝ] W) :
    part (LinearMap.ker R.toLinearMap) (gram A-gram B) ≤ frobSq (A-R) := by
  let K := LinearMap.ker R.toLinearMap
  have hh : part K (gram (A-R)) ≤ frobSq (A-R) :=
    (le_add_of_nonneg_right (part_nonnegative Kᗮ (A-R))).trans_eq (split_trace K _)
  refine le_trans ?_ hh
  rw [part_eq,part_eq]
  refine sum_le_sum fun i _ => ?_
  have he : R (stdOrthonormalBasis ℝ K i) = 0 := (stdOrthonormalBasis ℝ K i).2
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,gram_eval,gram_eval,gram_eval,
    ContinuousLinearMap.sub_apply,he,sub_zero]
  exact sub_le_self _ (sq_nonneg _)

theorem tail_charge (A R : E →L[ℝ] F) (B : E →L[ℝ] W) {k : ℕ}
    (hk : finrank ℝ (LinearMap.range R.toLinearMap) ≤ k) :
    tr (gram A-gram B) ≤ frobSq (A-R) + k*‖gram A-gram B‖ := by
  let K := LinearMap.ker R.toLinearMap
  have he : finrank ℝ Kᗮ ≤ k := by
    have hh := K.finrank_add_finrank_orthogonal
    have hr := R.toLinearMap.finrank_range_add_finrank_ker
    unfold K at *
    omega
  rw [←split_trace K]
  exact add_le_add (ker_part ..) ((part_bound ..).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (norm_nonneg _)))

theorem perturb_gram (A U : E →L[ℝ] F) :
    ‖gram (A+U) - gram A‖ ≤ 2*‖A‖*‖U‖+‖U‖^2 := by
  have hh : gram (A+U) - gram A =
      ((ContinuousLinearMap.adjoint A).comp U + (ContinuousLinearMap.adjoint U).comp A)
        + (ContinuousLinearMap.adjoint U).comp U := by
    ext x
    simp [gram]
    abel
  rw [hh]
  refine (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le ..)
      (ContinuousLinearMap.opNorm_comp_le ..)).trans_eq ?_))
    ((ContinuousLinearMap.opNorm_comp_le ..).trans_eq ?_)) <;>
      rw [LinearIsometryEquiv.norm_map] <;> try rw [LinearIsometryEquiv.norm_map]
  all_goals ring

end RenewableSelfRevision.Response
