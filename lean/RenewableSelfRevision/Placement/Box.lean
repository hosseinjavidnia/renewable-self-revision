import RenewableSelfRevision.Placement.Lowest
import Mathlib.MeasureTheory.Integral.Pi

/-! Product half-cosine mode on independent, possibly unequal widths. -/
noncomputable section
namespace RenewableSelfRevision.Placement.Box
open Set MeasureTheory Filter Energy Ground TraceFace Real
open scoped Classical RealInnerProductSpace
variable {ι : Type*} [Fintype ι] {a v : ι → ℝ} {γ : ℝ} {u : ℝ}

def freq (u : ℝ) := π/(2*u)
def base (u x : ℝ) := √(2/u) * cos (freq u*x)
def slope (u x : ℝ) := √(2/u) * (-sin (freq u*x)*freq u)
def mode (a x : ι → ℝ) := ∏ i, base (a i) (x i)
def other (a : ι → ℝ) (i : ι) (x : ι → ℝ) := ∏ j : Rest i, base (a j) (x j)
def rate (v a : ι → ℝ) := ∑ i, π^2 * v i / (8 * a i ^ 2)

theorem base_prime (u x : ℝ) : HasDerivAt (base u) (slope u x) x := by
  simpa only [base,slope,mul_one] using
    (((hasDerivAt_id' x).const_mul (freq u)).cos.const_mul (√(2/u)))

theorem slope_prime (u x : ℝ) : HasDerivAt (slope u) (-(freq u)^2 * base u x) x := by
  have he := ((((hasDerivAt_id' x).const_mul (freq u)).sin.neg.mul_const
    (freq u)).const_mul (√(2/u)))
  convert he using 1
  unfold base
  ring

theorem scalar_unit (hu : 0 < u) : (∫ x in Icc (0:ℝ) u, base u x ^ 2) = 1 := by
  let F := fun x => x/u + sin (π/u*x)/π
  have hc : Continuous (base u) := continuous_iff_continuousAt.mpr fun x =>
    (base_prime u x).continuousAt
  have hd (x : ℝ) : HasDerivAt F (base u x^2) x := by
    have hh := ((hasDerivAt_id' x).div_const u).add
      (((hasDerivAt_id' x).const_mul (π/u)).sin.div_const π)
    convert hh using 1
    rw [base,mul_pow,Real.sq_sqrt (by positivity),Real.cos_sq,
      show 2*(freq u*x) = π/u*x by unfold freq; ring]
    field_simp
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((hc.pow 2).intervalIntegrable ..)]
  simp [F,hu.ne']

theorem mode_unit (ha : ∀ i, 0 < a i) :
    (∫ x in Icc 0 a, mode a x ^ 2) = 1 := by
  rw [volume_pi,← pi_univ_Icc,Measure.restrict_pi_pi]
  unfold mode
  simp only [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_prod (fun i r => base (a i) r ^ 2)]
  exact Finset.prod_eq_one fun i _ => scalar_unit (ha i)

omit [Fintype ι] in
theorem section_rule (a : ι → ℝ) (i : ι) (y : Plane i) (r : ℝ) :
    put i y r ∈ Icc 0 a ↔ y ∈ Icc (0:Plane i) (fun j => a j) ∧ r ∈ Icc 0 (a i) := by
  rw [mem_Icc,put_nn]
  constructor
  · rintro ⟨⟨h,h'⟩,hh⟩
    exact ⟨⟨h,fun j => by simpa [put_other i _ _ j.2] using hh j.val⟩,
      h',by simpa using hh i⟩
  rintro ⟨⟨h,h'⟩,h1,h2⟩
  refine ⟨⟨h,h1⟩,fun j => ?_⟩
  by_cases hj : j = i
  · subst j; simpa using h2
  rw [put_other i _ _ hj]
  exact h' ⟨j,hj⟩

theorem factor (a : ι → ℝ) (i : ι) (x : ι → ℝ) :
    mode a x = base (a i) (x i) * other a i x := by
  unfold mode other
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_subtype (p:=fun j => j ≠ i) _ (by simp)]

theorem rest (a : ι → ℝ) (i : ι) (y : Plane i) (r : ℝ) :
    other a i (put i y r) = mode (fun j : Rest i => a j) y := by
  unfold other mode
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [put_other i _ _ j.2]

theorem mode_factor (a : ι → ℝ) (i : ι) (y : Plane i) (r : ℝ) :
    mode a (put i y r) = base (a i) r * mode (fun j : Rest i => a j) y := by
  rw [factor a i,put_apply,rest]

theorem mode_cont (a : ι → ℝ) : Continuous (mode a) := by
  unfold mode base
  exact continuous_finset_prod _ (fun i _ => by fun_prop)

omit [Fintype ι] in
theorem geometry (hγ : 0 < γ) (hl : ∀ i, γ ≤ a i) (hu : ∀ i, a i ≤ 1) :
    Joint.Geometry (Icc 0 a) γ :=
  ⟨convex_Icc ..,fun _ h _ h' h'' => ⟨h',h''.trans h.2⟩,
    ⟨fun _ => hγ.le,hl⟩,fun _ h i => (h.2 i).trans (hu i),fun _ h => h.1,hγ,isCompact_Icc⟩


def wave (v : ι → ℝ) (ha : ∀ i, 0 < a i) : Wave (Icc 0 a) v (rate v a) where
  w := mode a
  d i x := slope (a i) (x i) * other a i x
  k i x := -(freq (a i))^2 * mode a x
  wc := mode_cont a
  dc i := by
    apply Continuous.mul
    · unfold slope
      fun_prop
    unfold other base
    exact continuous_finset_prod _ (fun j _ => by fun_prop)
  kc i := continuous_const.mul (mode_cont a)
  wd i y r := by
    simp only [mode_factor a i,put_apply,rest]
    exact (base_prime _ _).mul_const _
  dk i y r := by
    simp only [mode_factor a i,put_apply,rest,← mul_assoc]
    exact (slope_prime _ _).mul_const _
  lower i y := by simp [slope]
  upper i y := by
    by_cases h : y ∈ Icc (0:Plane i) (fun j => a j)
    · refine Or.inr ⟨a i,(ha i).le,fun r => by rw [section_rule, and_iff_right h],?_⟩
      rw [mode_factor a i,base,show freq (a i)*a i = π/2 by
        unfold freq; have hp := ha i; field_simp]
      simp
    · exact Or.inl fun r => mt (fun hr => ((section_rule a i y r).mp hr).1) h
  nonnegative x hx := by
    apply Finset.prod_nonneg
    intro i _
    have hp := ha i
    have hc : 0 ≤ freq (a i) := by unfold freq; positivity
    have hh : freq (a i) * a i = π/2 := by unfold freq; field_simp
    exact mul_nonneg (Real.sqrt_nonneg _) (cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans (mul_nonneg hc (hx.1 i)),
        (mul_le_mul_of_nonneg_left (hx.2 i) hc).trans hh.le⟩)
  unit := mode_unit ha
  eigen x _ := by
    rw [rate,← Finset.sum_neg_distrib,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp := ha i
    unfold freq
    field_simp
    ring

theorem ground_state (hg : Joint.Geometry (Icc 0 a) γ) (hv : ∀ i, 0 < v i)
    (g : Trial (Icc 0 a)) (hm : Lowest v g) :
    ⇑g.amp =ᵐ[volume] (Icc 0 a).indicator (mode a) ∧ cost v g = rate v a ∧
      ∀ i, surface g i = 2 / a i := by
  have ha (i : ι) := hg.pos.trans_le (hg.box.2 i)
  let W := wave v ha
  rw [W.identify hg hv g hm]
  refine ⟨W.amp hg,W.cost_eq hg,fun i => ?_⟩
  rw [W.trace hg]
  have he : face (Icc 0 a) i = Icc (0:Plane i) (fun j => a j) := by
    ext y
    change put i y 0 ∈ Icc 0 a ↔ _
    rw [section_rule,and_iff_left ⟨le_rfl,(ha i).le⟩]
  change (∫ y in face (Icc 0 a) i, mode a (put i y 0) ^ 2) = _
  rw [he]
  simp only [mode_factor a i,mul_pow]
  rw [integral_const_mul,mode_unit (a:=fun j : Rest i => a j) (fun j => ha j)]
  have hp := ha i
  rw [base,mul_zero,cos_zero,mul_one,mul_one,Real.sq_sqrt (by positivity)]

end RenewableSelfRevision.Placement.Box
