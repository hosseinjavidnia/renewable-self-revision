import RenewableSelfRevision.Placement.Triangle

noncomputable section
namespace RenewableSelfRevision.Placement.Tri
open Set MeasureTheory Filter Energy Ground TraceFace Real
open scoped Classical RealInnerProductSpace
variable (i : Bool)

def alt (i : Bool) : Rest i := ⟨!i,by cases i <;> decide⟩

theorem coords (x : X) : x true+x false = x i + x (!i) := by
  cases i <;> simp [add_comm]

theorem cosine_swap (x : X) : mode x = √2 * (cosine (x i) + cosine (x (!i))) := by
  cases i <;> simp [mode,add_comm]

theorem width (y : Plane i) (r : ℝ) :
    put i y r ∈ region ↔ y (alt i) ∈ Icc 0 1 ∧ r ∈ Icc 0 (1-y (alt i)) := by
  have he : put i y r (!i) = y (alt i) := put_other i y r (alt i).2
  rw [region,mem_setOf,coords i,put_apply,he,put_nn]
  constructor
  · rintro ⟨⟨h,h'⟩,hh⟩
    exact ⟨⟨h _,by linarith⟩,h',by linarith⟩
  rintro ⟨⟨hy,hy'⟩,hr,hr'⟩
  have hu : ∀ j : Rest i, j = alt i := by
    rintro ⟨j,hj⟩
    apply Subtype.ext
    cases i <;> cases j <;> first | rfl | contradiction
  exact ⟨⟨fun j => hu j ▸ hy,hr⟩,by linarith⟩

theorem mode_other (y : Plane i) (r : ℝ) :
    mode (put i y r) = √2 * (cosine r + cosine (y (alt i))) := by
  rw [cosine_swap i,put_apply,show put i y r (!i) = y (alt i) from put_other i _ _ (alt i).2]

theorem mode_nn (x : X) (h : x ∈ region) : 0 ≤ mode x := by
  have h1 : 0 ≤ x true := h.1 true
  have h2 : 0 ≤ x false := h.1 false
  have h3 : x true ≤ 1 - x false := by linarith [h.2]
  have h4 : cosine (1-x false) ≤ cosine (x true) :=
    cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le h1)
      (by nlinarith [pi_pos]) (mul_le_mul_of_nonneg_left h3 pi_pos.le)
  rw [flip] at h4
  exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)

def variance : X := fun _ => 1/2

def wave : Wave region variance (π^2/4) where
  w := mode
  d j x := √2 * (-sin (π*x j)*π)
  k j x := √2 * (-π^2 * cosine (x j))
  wc := mode_cont
  dc _ := by fun_prop
  kc _ := by unfold cosine; fun_prop
  wd j y r := by
    simp only [mode_other j,put_apply]
    have hh := ((((hasDerivAt_id' r).const_mul π).cos.add_const
      (cosine (y (alt j)))).const_mul (√2))
    simpa only [cosine,mul_one] using hh
  dk j y r := by
    simp only [put_apply]
    have hh := ((((hasDerivAt_id' r).const_mul π).sin.neg.mul_const π).const_mul (√2))
    convert hh using 1
    unfold cosine
    ring
  lower j y := by simp
  upper j y := by
    by_cases h : y (alt j) ∈ Icc 0 1
    · refine Or.inr ⟨1-y (alt j),sub_nonneg.mpr h.2,fun r =>
        (width j y r).trans (and_iff_right h),?_⟩
      rw [mode_other,flip,neg_add_cancel,mul_zero]
    exact Or.inl fun r => mt (fun hr => ((width j y r).mp hr).1) h
  nonnegative := mode_nn
  unit := mode_unit
  eigen x _ := by
    rw [Fintype.sum_bool,mode]
    unfold variance
    ring

theorem face_value : (∫ y in face region i, mode (put i y 0) ^ 2) = 3 := by
  letI : Unique (Rest i) := ⟨⟨alt i⟩,by
    rintro ⟨j,hj⟩
    apply Subtype.ext
    cases i <;> cases j <;> first | rfl | contradiction⟩
  let p := (Icc (0:ℝ) 1).indicator (fun r => (√2 * (1 + cosine r))^2)
  have he (y : Plane i) :
      (face region i).indicator (fun z => mode (put i z 0)^2) y = p (y (alt i)) := by
    have hm : y ∈ face region i ↔ y (alt i) ∈ Icc 0 1 := by
      change put i y 0 ∈ region ↔ _
      rw [width,and_iff_left_of_imp (fun h => ⟨le_rfl,sub_nonneg.mpr h.2⟩)]
    by_cases h : y (alt i) ∈ Icc 0 1 <;> simp [p,hm,h,mode_other,cosine]
  rw [← integral_indicator (face_meas geometry i)]
  refine (integral_congr_ae (Eventually.of_forall he)).trans ?_
  refine ((volume_preserving_piUnique (fun _ : Rest i => ℝ)).integral_comp' p).trans ?_
  unfold p
  rw [integral_indicator measurableSet_Icc,face_scalar]

theorem ground_state (g : Trial region) (hm : Lowest variance g) :
    ⇑g.amp =ᵐ[volume] region.indicator mode ∧ cost variance g = π^2/4 ∧
      ∀ j, surface g j = 3 := by
  rw [wave.identify geometry (by intro j; unfold variance; norm_num) g hm]
  refine ⟨wave.amp geometry,wave.cost_eq geometry,fun j =>
    (wave.trace geometry j).trans ?_⟩
  convert face_value j using 1
  congr 5
  apply Subsingleton.elim

end RenewableSelfRevision.Placement.Tri
