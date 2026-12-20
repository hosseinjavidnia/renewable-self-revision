import RenewableSelfRevision.Energy.Test
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Classical distributional characterization of the form domain.
Every test is supported strictly inside the open orthant. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical ContDiff
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {f g : Space ι} {φ : (ι → ℝ) → ℝ} (i : ι) {t : ℝ}

def orthant (ι : Type*) := {x : ι → ℝ | ∀ i, 0 < x i}
def Test (φ : (ι → ℝ) → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ orthant ι

def Distributional (i : ι) (f g : Space ι) :=
  ∀ φ : (ι → ℝ) → ℝ, Test φ →
    (∫ x, φ x * g x) = -(∫ x, fderiv ℝ φ x (Pi.single i 1) * f x)

def testVec (h : Test φ) : Space ι :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).toLp _

theorem testVec_ae (h : Test φ) : ⇑(testVec h) =ᵐ[volume] φ :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).coeFn_toLp

theorem against (h : Test φ) (f : Space ι) :
    ⟪testVec h,f⟫ = ∫ x, φ x*f x := by
  rw [inner_eq]
  exact integral_congr_ae ((testVec_ae h).mono fun _ he => by dsimp; rw [he])

def along (i : ι) (t : ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) := φ (x-Pi.single i t)

theorem shift_test (h : Test φ) (ht : 0 ≤ t) : Test (along i t φ) := by
  have he : along i t φ = φ ∘ (Homeomorph.addRight (-(Pi.single i t))) := rfl
  refine ⟨h.1.comp (contDiff_id.sub contDiff_const),?_,?_⟩
  · rw [he]; exact h.2.1.comp_homeomorph _
  · intro x hx j
    have hc : x-Pi.single i t ∈ tsupport φ := by
      exact closure_minimal (s:=Function.support (along i t φ)) (t:=(fun y : ι → ℝ => y-(Pi.single i t : ι → ℝ)) ⁻¹' tsupport φ)
        (fun y hy => subset_tsupport φ (show φ (y-Pi.single i t) ≠ 0 from hy))
        ((isClosed_tsupport φ).preimage (continuous_id.sub (continuous_const (y:= (Pi.single i t : ι → ℝ))))) hx
    exact (h.2.2 hc j).trans_le (sub_le_self _ (axis_nn i ht j))

theorem pair_move (h : Test φ) (f : Space ι) (ht : 0 ≤ t) :
    ⟪testVec h,(coord i).S t f⟫ = ∫ x, along i t φ x*f x := by
  have he : ⟪testVec h,(coord i).S t f⟫ = ⟪testVec h,move (Pi.single i t) f⟫ := by
    rw [against,against]
    apply integral_congr_ae
    filter_upwards [coord_ae i ht f,move_ae (Pi.single i t) f] with x hx hx'
    by_cases hn : φ x = 0
    · simp [hn]
    have h0 := h.2.2 (subset_tsupport φ hn)
    rw [hx,hx',if_pos (show 0 ≤ x from fun j => (h0 j).le)]
  rw [he,← neg_neg (Pi.single i t : ι → ℝ),← move_adj,inner_eq]
  apply integral_congr_ae
  filter_upwards [move_ae (-Pi.single i t) (testVec h),ae_add (-Pi.single i t) (testVec_ae h)]
    with x hx he'
  rw [hx,he']
  rfl

theorem along_cont (h : Test φ) (s : ℝ) : Continuous (along i s φ) :=
  h.1.continuous.comp (continuous_id.sub (continuous_const (y:= (Pi.single i s : ι → ℝ))))

theorem along_fd (h : Test φ) (x : ι → ℝ) :
    fderiv ℝ (along i t φ) x = fderiv ℝ φ (x-Pi.single i t) := by
  have h3 := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const (Pi.single i t)
  exact ((h.1.differentiable (by simp) _).hasFDerivAt.comp x h3).fderiv

theorem along_point (h : Test φ) (x : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun r => along i r φ x) (-(fderiv ℝ φ (x-Pi.single i s) (Pi.single i 1))) s := by
  let e : ι → ℝ := Pi.single i 1
  have h1 : HasDerivAt (fun r : ℝ => x-Pi.single i r) (-e) s := by
    have hh := ((hasDerivAt_id' s).smul_const e).const_sub x
    have he (r : ℝ) : r • e = Pi.single i r := by
      funext j
      by_cases h : j = i
      · subst j; simp [e]
      · simp [e,Pi.single_eq_of_ne h]
    simpa only [one_smul,he] using hh
  have h2 := ((h.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1)
  rw [map_neg] at h2
  exact h2

theorem along_deriv (h : Test φ) (hf : Integrable f volume) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, along i s φ x*f x)
      (-(∫ x, fderiv ℝ (along i t φ) x (Pi.single i 1)*f x)) t := by
  let e : ι → ℝ := Pi.single i 1
  let d := fun x => fderiv ℝ φ x e
  have hc : Continuous d := (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (h.2.1.fderiv_apply ℝ e).exists_bound_of_continuous hc
  let F := fun s x => along i s φ x*f x
  let D := fun (s : ℝ) (x : ι → ℝ) => -d (x-Pi.single i s)*f x
  have h2 : HasCompactSupport (along i t φ) := by
    exact h.2.1.comp_homeomorph (Homeomorph.addRight (-(Pi.single i t : ι → ℝ)))
  have hi : Integrable (F t) volume := ((along_cont i h t).memLp_of_hasCompactSupport
    (p:=2) h2).integrable_mul (Lp.memLp f)
  have hc' : Continuous (fun x : ι → ℝ => d (x-Pi.single i t)) :=
    hc.comp (continuous_id.sub (continuous_const (y:= (Pi.single i t : ι → ℝ))))
  have he (x : ι → ℝ) (s : ℝ) : HasDerivAt (fun r => F r x) (D s x) s :=
    (along_point i h x s).mul_const (f x)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=F) (F':=D) (x₀:=t) (bound:=fun x => C*‖f x‖) zero_lt_one
    (Eventually.of_forall fun s => (along_cont i h s).aestronglyMeasurable.mul hf.aestronglyMeasurable) hi
    (hc'.neg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x s _ => by
      unfold D
      rw [norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    (hf.norm.const_mul C) (Eventually.of_forall fun x s _ => he x s)
  simp_rw [along_fd i h]
  simpa only [D,d,e,neg_mul,integral_neg] using hd.2

end RenewableSelfRevision.Energy
