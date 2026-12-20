import RenewableSelfRevision.Sparse.Inverse
import RenewableSelfRevision.Sparse.Positive

noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  {Q : Matrix S S ℝ} (H : Matrix S S ℝ) {μ : S → ℝ}

theorem branch (hq : Stochastic Q) (h : Mixing Q μ) :
    ∃ (v : ℝ → S → ℝ) (f : ℝ → ℝ),
      v 0 = 1 ∧ AnalyticAt ℝ v 0 ∧ HasDerivAt v (potential Q μ (H *ᵥ 1)) 0 ∧
      (∀ p, μ ⬝ᵥ v p = 1) ∧ f 0 = 1 - isolated H μ ∧ AnalyticAt ℝ f 0 ∧
      HasDerivAt f (correction Q H μ) 0 ∧ ∀ᶠ p in 𝓝 0,
        (∀ i, 0 < v p i) ∧ 0 < 1-p*f p ∧ mix Q H p *ᵥ v p = (1-p*f p) • v p := by
  obtain ⟨y,hy,hy',dy,he⟩ := local_solution H hq h
  let v := fun p => shape μ (y p)
  let f := fun p => 1 - μ ⬝ᵥ (H *ᵥ v p)
  have hz : v 0 = 1 := by simp [v,hy,shape]
  have ha (j : S) : AnalyticAt ℝ (fun p => y p j) 0 := (analyticAt_pi_iff.mp hy') j
  have hd (j : S) := (hasDerivAt_pi.mp dy) j
  have hv : AnalyticAt ℝ v 0 := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    simp only [shape_apply,dotProduct]
    exact AnalyticAt.add analyticAt_const ((ha i).sub (Finset.analyticAt_fun_sum _
      (fun j _ => AnalyticAt.mul analyticAt_const (ha j))))
  have dv : HasDerivAt v (potential Q μ (H *ᵥ 1)) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have ht := ((hd i).sub (HasDerivAt.fun_sum (u:=univ) (fun j _ =>
      (hd j).const_mul (μ j)))).const_add 1
    change HasDerivAt (fun p => 1 + (y p i - μ ⬝ᵥ y p))
      (tangent Q H μ i - μ ⬝ᵥ tangent Q H μ) 0 at ht
    rw [tangent_mean H hq h] at ht
    simpa [v,shape_apply,tangent] using ht
  have ht (p : ℝ) : μ ⬝ᵥ v p = 1 := by
    simp [v,shape,dotProduct_add,dotProduct_sub,dotProduct_smul,h.total hq]
  have hf : AnalyticAt ℝ f 0 := by
    simp only [f,dotProduct_mulVec]
    exact AnalyticAt.sub analyticAt_const (Finset.analyticAt_fun_sum _
      (fun j _ => AnalyticAt.mul analyticAt_const ((analyticAt_pi_iff.mp hv) j)))
  have df : HasDerivAt f (correction Q H μ) 0 := by
    simp only [f,h.correction_eq,dotProduct_mulVec]
    exact (HasDerivAt.fun_sum (u:=univ) (fun j _ =>
      ((hasDerivAt_pi.mp dv) j).const_mul ((μ ᵥ* H) j))).const_sub _
  refine ⟨v,f,hz,hv,dv,ht,by simp [f,hz,isolated],hf,df,?_⟩
  have hpos : ∀ᶠ p in 𝓝 0, ∀ i, 0 < v p i :=
    eventually_all.mpr fun i => ((analyticAt_pi_iff.mp hv) i).continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < v 0 i by simp [hz]))
  have hp : ∀ᶠ p in 𝓝 0, 0 < 1-p*f p :=
    (continuousAt_const.sub (continuousAt_id.mul hf.continuousAt)).eventually
      (lt_mem_nhds (show (0:ℝ) < 1-(0:ℝ)*f 0 by simp))
  filter_upwards [hpos,hp,he] with p h1 h2 h3
  have h4 : mix Q H p *ᵥ v p = (1+μ ⬝ᵥ y p) • v p := h3
  have h5 := congrArg (fun z => μ ⬝ᵥ z) h4
  simp only [mix,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_mulVec,h.stationary,ht,mul_one] at h5
  have hh : 1 + μ ⬝ᵥ y p = 1 - p*f p := by
    rw [←h5]
    simp only [f,dotProduct_mulVec]
    ring
  exact ⟨h1,h2,hh ▸ h4⟩

omit [Fintype S] [DecidableEq S] [Nonempty S] in
theorem mix_nn {H : Matrix S S ℝ} (hq : NN Q) (hh : NN H) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) : NN (mix Q H p) := fun _ _ =>
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (hq _ _)) (mul_nonneg hp (hh _ _))

end RenewableSelfRevision.Sparse
