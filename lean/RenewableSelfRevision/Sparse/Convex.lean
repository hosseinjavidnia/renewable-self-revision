import RenewableSelfRevision.Sparse.Trigonometry
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Convexity at finite capacity by interpolation of positive
eigenvectors. The independent sign supplies strict convexity. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology
variable {B : ℕ}

def slopeEntry (B : ℕ) (i j : Site B) : ℝ :=
  if i.val=0 ∧ j.val=0 then -(B:ℝ)⁻¹ else 0

theorem entry (B : ℕ) (z : ℝ) (i j : Site B) :
    matrix B z i j = matrix B 0 i j * exp (slopeEntry B i j * z) := by
  by_cases h : i.val=0 ∧ j.val=0
  · simp [matrix,slopeEntry,h.1,h.2,div_eq_mul_inv,mul_comm]
  simp only [Fin.val_eq_zero_iff] at h
  simp [matrix,slopeEntry,h]

def normalized (z r : ℝ) (x : Site B → ℝ) (i j : Site B) :=
  matrix B z i j * x j / (r * x i)

theorem normalized_eq {z r : ℝ} {x : Site B → ℝ} (hr : 0 < r)
    (hx : ∀ i, 0 < x i) (i j : Site B) :
    normalized z r x i j = matrix B 0 i j *
      exp (slopeEntry B i j * z + log (x j) - (log r + log (x i))) := by
  rw [normalized,entry,exp_sub,exp_add,exp_add,exp_log (hx _),exp_log hr,exp_log (hx _)]
  ring

theorem normalized_sum {z r : ℝ} {x : Site B → ℝ} (hr : 0 < r) (hx : ∀ i, 0 < x i)
    (he : matrix B z *ᵥ x = r • x) (i : Site B) : ∑ j, normalized z r x i j = 1 := by
  simp only [normalized,←sum_div]
  exact (div_eq_iff (mul_pos hr (hx i)).ne').mpr ((congrFun he _).trans (one_mul _).symm)

theorem normalized_mix {x y : Site B → ℝ} {a b s t r q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hr : 0 < r) (hq : 0 < q) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (i j : Site B) :
    normalized (a*s+b*t) (exp (a*log r+b*log q))
      (fun i => exp (a*log (x i)+b*log (y i))) i j ≤
      a * normalized s r x i j + b * normalized t q y i j := by
  rw [normalized_eq (exp_pos _) (fun _ => exp_pos _) i j,normalized_eq hr hx,normalized_eq hq hy,
    mul_left_comm a,mul_left_comm b,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (nn _ _ _ _)
  simp only [log_exp]
  convert (convexOn_exp.2 (mem_univ (slopeEntry B i j*s+log (x j)-(log r+log (x i))))
    (mem_univ (slopeEntry B i j*t+log (y j)-(log q+log (y i)))) ha hb hab) using 2
  simp only [smul_eq_mul]
  ring

theorem log_convex (B : ℕ) : ConvexOn ℝ univ (fun z => log (rho B z)) := by
  refine ⟨convex_univ,fun s _ t _ a b ha hb hab => ?_⟩
  let z := a*s + b*t
  obtain ⟨x,_,hx,_,ex,_⟩ := irreducible_vectors (nn B s) (connected s)
  obtain ⟨y,_,hy,_,ey,_⟩ := irreducible_vectors (nn B t) (connected t)
  let r := exp (a*log (rho B s)+b*log (rho B t))
  let v := fun i => exp (a*log (x i)+b*log (y i))
  have hv : ∀ i, 0 < v i := fun i => exp_pos _
  have hr : 0 < r := exp_pos _
  have hh : matrix B z *ᵥ v ≤ r • v := by
    intro i
    have hc := sum_le_sum (s:=Finset.univ) (fun j _ =>
      normalized_mix (s:=s) (t:=t) ha hb hab (positive B s) (positive B t) hx hy i j)
    rw [sum_add_distrib,←mul_sum,←mul_sum,normalized_sum (positive B s) hx ex,
      normalized_sum (positive B t) hy ey,mul_one,mul_one,hab] at hc
    simp only [normalized,←sum_div] at hc
    exact (div_le_one (mul_pos hr (hv _))).mp hc
  obtain ⟨_,l,_,hl,_,el⟩ := irreducible_vectors (nn B z) (connected z)
  have he : l ⬝ᵥ (matrix B z *ᵥ v) ≤ l ⬝ᵥ (r • v) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hl i).le
  rw [dotProduct_mulVec,el,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at he
  have hp : 0 < l ⬝ᵥ v := sum_pos (fun i _ => mul_pos (hl _) (hv _)) univ_nonempty
  exact (log_le_log (positive B z) ((mul_le_mul_iff_left₀ hp).mp he)).trans_eq (log_exp _)

theorem cosh_deriv (B : ℕ) (z : ℝ) :
    HasDerivAt (fun z : ℝ => log (cosh (z/B))) (sinh (z/B)*(1/B)/cosh (z/B)) z :=
  (((hasDerivAt_id' z).div_const _).cosh.log (cosh_pos _).ne')

theorem cosh_strict (hB : 0 < B) :
    StrictConvexOn ℝ univ (fun z : ℝ => log (cosh (z/B))) := by
  apply strictConvexOn_of_deriv2_pos convex_univ
  · exact fun z _ => (cosh_deriv B z).continuousAt.continuousWithinAt
  intro z _
  have he : deriv (fun z : ℝ => log (cosh (z/B))) =
      fun z => sinh (z/B)*(1/B)/cosh (z/B) := funext fun _ => (cosh_deriv _ _).deriv
  have d := (hasDerivAt_id' z).div_const (B:ℝ)
  have h := (d.sinh.mul_const (1/(B:ℝ))).div d.cosh (cosh_pos _).ne'
  rw [Function.iterate_succ_apply,Function.iterate_one,he]
  refine lt_of_lt_of_eq ?_ h.deriv.symm
  apply div_pos _ (pow_pos (cosh_pos _) _)
  rw [show cosh (z/B)*(1/B)*(1/B)*cosh (z/B) -
      sinh (z/B)*(1/B)*(sinh (z/B)*(1/B)) =
      (cosh (z/B)^2 - sinh (z/B)^2)*(1/B)^2 by ring,cosh_sq_sub_sinh_sq]
  positivity

theorem strict (hB : 0 < B) : StrictConvexOn ℝ univ (objective B) := by
  have h := ((log_convex B).smul (show (0:ℝ) ≤ 2 by norm_num)).add_strictConvexOn (cosh_strict hB)
  refine ⟨convex_univ,fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hh := mul_lt_mul_of_pos_left (h.2 hx hy hxy ha hb hab) (show (0:ℝ) < B^2 by positivity)
  simp only [smul_eq_mul,Pi.add_apply,objective] at hh ⊢
  linarith

end RenewableSelfRevision.Sparse.Residual
