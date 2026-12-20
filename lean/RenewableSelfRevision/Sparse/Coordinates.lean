import RenewableSelfRevision.Sparse.Poisson
import RenewableSelfRevision.Perron.Analytic

/-! Inverting the eigenvalue equation without assuming that every
state is recurrent. A scalar and a centered vector share one coordinate. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] (Q H : Matrix S S ℝ) (μ : S → ℝ)

def mix (p : ℝ) := (1-p) • Q + p • H
def shape (x : S → ℝ) := (1 : S → ℝ) + (x - (μ ⬝ᵥ x) • (1 : S → ℝ))

def chart (z : ℝ × (S → ℝ)) : ℝ × (S → ℝ) :=
  (z.1,(1+μ ⬝ᵥ z.2) • shape μ z.2 - mix Q H z.1 *ᵥ shape μ z.2)

theorem shape_apply (x : S → ℝ) (i : S) : shape μ x i = 1 + (x i - μ ⬝ᵥ x) := by
  simp [shape]

theorem chart_zero (hq : Stochastic Q) : chart Q H μ 0 = 0 := by
  simp [chart,shape,mix,hq.2]

theorem chart_analytic : AnalyticAt ℝ (chart Q H μ) 0 := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ (S → ℝ)).analyticAt 0
  have hg (j : S) := (Perron.Block.evalRow j).analyticAt 0
  have ha : AnalyticAt ℝ (fun z : ℝ × (S → ℝ) => μ ⬝ᵥ z.2) 0 :=
    Finset.analyticAt_fun_sum _ (fun j _ => AnalyticAt.mul analyticAt_const (hg j))
  have hs (j : S) : AnalyticAt ℝ (fun z : ℝ × (S → ℝ) => shape μ z.2 j) 0 := by
    simp only [shape_apply]
    exact AnalyticAt.add analyticAt_const ((hg j).sub ha)
  apply AnalyticAt.prod hf
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mix,Matrix.add_apply,Matrix.smul_apply,
    mulVec,dotProduct]
  apply AnalyticAt.sub
  · exact (AnalyticAt.add analyticAt_const ha).mul (hs i)
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (((AnalyticAt.sub analyticAt_const hf).mul analyticAt_const).add
    (hf.mul analyticAt_const)).mul (hs j)

theorem shape_deriv (w : S → ℝ) (i : S) :
    HasDerivAt (fun t : ℝ => shape μ (t • w) i) (w i - μ ⬝ᵥ w) 0 := by
  simp only [shape_apply,Pi.smul_apply,dotProduct_smul,smul_eq_mul]
  have d := hasDerivAt_id' (0:ℝ)
  simpa using (((d.mul_const (w i)).sub (d.mul_const (μ ⬝ᵥ w))).const_add 1)

theorem mix_deriv (w : ℝ × (S → ℝ)) (i j : S) :
    HasDerivAt (fun t : ℝ => mix Q H (t*w.1) i j * shape μ (t • w.2) j)
      ((-w.1 * Q i j + w.1 * H i j) + Q i j * (w.2 j - μ ⬝ᵥ w.2)) 0 := by
  have d := (hasDerivAt_id' (0:ℝ)).mul_const w.1
  have h := ((((d.const_sub 1).mul_const (Q i j)).add
    (d.mul_const (H i j))).mul (shape_deriv μ w.2 j))
  simpa [mix,shape_apply] using h

theorem chart_deriv (hq : Stochastic Q) (w : ℝ × (S → ℝ)) :
    fderiv ℝ (chart Q H μ) 0 w = (w.1,
      w.2 - Q *ᵥ w.2 + (μ ⬝ᵥ w.2) • (1:S → ℝ) - w.1 • (H *ᵥ 1 - 1)) := by
  have hd : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have hf := (chart_analytic Q H μ).hasStrictFDerivAt.hasFDerivAt
  have h := HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf :
    HasFDerivAt (chart Q H μ) (fderiv ℝ (chart Q H μ) 0) ((0:ℝ) • w)) hd
  refine h.unique ?_
  apply HasDerivAt.prodMk
  · simpa using (hasDerivAt_id' (0:ℝ)).mul_const w.1
  apply hasDerivAt_pi.mpr
  intro i
  have ha : HasDerivAt (fun t : ℝ => 1 + μ ⬝ᵥ (t • w.2)) (μ ⬝ᵥ w.2) 0 := by
    simpa [dotProduct_smul] using (((hasDerivAt_id' (0:ℝ)).mul_const (μ ⬝ᵥ w.2)).const_add 1)
  have he := (ha.mul (shape_deriv μ w.2 i)).sub
    (HasDerivAt.fun_sum (u:=univ) (fun j _ => mix_deriv Q H μ w i j))
  convert he using 1
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.one_apply,mulVec,dotProduct,
    shape_apply,zero_smul,Pi.zero_apply,mul_one,mul_sub,sum_add_distrib,sum_sub_distrib,
    ←mul_sum,←sum_mul,hq.total,zero_mul,mul_zero,sum_const_zero]
  ring

end RenewableSelfRevision.Sparse
