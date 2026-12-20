import RenewableSelfRevision.Verified.Heat.Segment

/-! Eigenfunctions of the reflected heat flow. -/
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal
variable {L D : ℝ} (h : 0 < L)

theorem normal_cos (x k : ℝ) (v : ℝ≥0) :
    (∫ z, cos (k*(x+z)) ∂gaussianReal 0 v) =
      exp (-(v:ℝ)*k^2/2) * cos (k*x) := by
  have hm := gaussianReal_map_const_add (μ:=0) (v:=v) x
  rw [zero_add] at hm
  have hi : Integrable (fun z : ℝ => Complex.exp ((↑(k*z):ℂ)*Complex.I)) (gaussianReal x v) :=
    .of_bound (by fun_prop) 1
      (Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have he := integral_re hi
  simp only [RCLike.re_eq_complex_re,Complex.exp_ofReal_mul_I_re] at he
  have hf : (∫ z, Complex.exp ((↑(k*z):ℂ)*Complex.I) ∂gaussianReal x v) =
      charFun (gaussianReal x v) k := by simp [charFun_apply_real]
  rw [hf,charFun_gaussianReal,Complex.exp_re] at he
  have hc : Continuous (fun z : ℝ => cos (k*z)) := by fun_prop
  rw [← integral_map (μ:=gaussianReal 0 v) (φ:=fun z => x+z) (by fun_prop)
    hc.aestronglyMeasurable,hm,he]
  simp [pow_two,neg_div]

theorem fold_cos {k : ℝ} (hk : sin (k*L) = 0) (x : ℝ) :
    cos (k * (fold h x : ℝ)) = cos (k*x) := by
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hk
  let m := round ((2*L)⁻¹*x)
  have he : (fold h x : ℝ) = |x-(m:ℝ)*(2*L)| := AddCircle.norm_eq _
  have aux : k*(x-m*(2*L)) = k*x - ((m*n:ℤ):ℝ)*(2*π) := by
    rw [Int.cast_mul]
    linear_combination 2*(m:ℝ)*hn
  rw [he]
  rcases le_total 0 (x-m*(2*L)) with hx|hx
  · rw [abs_of_nonneg hx,aux,cos_sub_int_mul_two_pi]
  · rw [abs_of_nonpos hx,mul_neg,cos_neg,aux,cos_sub_int_mul_two_pi]

theorem mode (hd : 0 < D) {k : ℝ} (hk : sin (k*L) = 0)
    {f : Data L} {a : ℝ} (hf : ∀ x : Segment L, f x = a*cos (k*x)) {t : ℝ} (ht : 0 ≤ t) :
    (intervalHeat h hd).T t f = exp (-(D*k^2)*t) • f := by
  ext x
  rw [formula,ContinuousMap.smul_apply,smul_eq_mul,hf x]
  simp_rw [hf,fold_cos h hk]
  rw [integral_const_mul,normal_cos,Real.coe_toNNReal _ (by positivity)]
  rw [show -(2*D*t)*k^2/2 = -(D*k^2)*t by ring]
  ring

theorem mode_generator (hd : 0 < D) {k : ℝ} (hk : sin (k*L) = 0)
    {f : Data L} {a : ℝ} (hf : ∀ x : Segment L, f x = a*cos (k*x)) :
    (intervalHeat h hd).Generator f ((-(D*k^2)) • f) := by
  have hD := (((hasDerivAt_id' (0:ℝ)).const_mul (-(D*k^2))).exp.smul_const f)
  rw [mul_zero,exp_zero,one_mul,mul_one] at hD
  exact hD.hasDerivWithinAt.congr (fun t ht => mode h hd hk hf ht) (mode h hd hk hf le_rfl)

end RenewableSelfRevision.Neumann

