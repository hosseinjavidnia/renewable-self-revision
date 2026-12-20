import RenewableSelfRevision.Placement.Box

/-! Exact normalization of the triangle mode by reflecting the square.
The line integral is computed directly, including the factor of two
from the squared normalization. -/
noncomputable section
namespace RenewableSelfRevision.Placement.Tri
open Set MeasureTheory Filter Energy Ground TraceFace Real
open scoped Classical RealInnerProductSpace

abbrev X := Bool → ℝ
def region := {x : X | 0 ≤ x ∧ x true + x false ≤ 1}
def square := Icc (0:X) 1
def cosine (x : ℝ) := cos (π*x)
def mode (x : X) := √2 * (cosine (x true) + cosine (x false))

theorem cos_int : (∫ x in Icc (0:ℝ) 1, cosine x) = 0 := by
  let F := fun x => sin (π*x)/π
  have hc : Continuous cosine := by unfold cosine; fun_prop
  have hd (x : ℝ) : HasDerivAt F (cosine x) x := by
    simpa [cosine,Real.pi_ne_zero] using
      (((hasDerivAt_id' x).const_mul π).sin.div_const π)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable ..)]
  simp [F]

theorem cos_sq_int : (∫ x in Icc (0:ℝ) 1, cosine x ^ 2) = 1/2 := by
  let F := fun x => x/2 + sin (2*π*x)/(4*π)
  have hc : Continuous cosine := by unfold cosine; fun_prop
  have hd (x : ℝ) : HasDerivAt F (cosine x^2) x := by
    have hh := ((hasDerivAt_id' x).div_const 2).add
      (((hasDerivAt_id' x).const_mul (2*π)).sin.div_const (4*π))
    convert hh using 1
    rw [cosine,Real.cos_sq,mul_assoc]
    field_simp
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((hc.pow 2).intervalIntegrable ..)]
  simp [F]

theorem one_int : (∫ _ in Icc (0:ℝ) 1, (1:ℝ)) = 1 := by
  simp [Real.volume_real_Icc]

theorem box_product (f g : ℝ → ℝ) :
    (∫ x in square, f (x true)*g (x false)) =
      (∫ t in Icc (0:ℝ) 1, f t) * (∫ s in Icc (0:ℝ) 1, g s) := by
  let k := fun i : Bool => if i then f else g
  have h := integral_fintype_prod_eq_prod (μ:=fun _ => volume.restrict (Icc (0:ℝ) 1)) k
  rw [square,volume_pi,← pi_univ_Icc,Measure.restrict_pi_pi]
  simpa only [k,Fintype.prod_bool,if_true,Bool.false_eq_true,if_false] using h

theorem mode_cont : Continuous mode := by unfold mode cosine; fun_prop

theorem square_int : (∫ x in square, mode x ^ 2) = 2 := by
  let f := fun x : X => cosine (x true)^2
  let g := fun x : X => cosine (x false)^2
  let h := fun x : X => cosine (x true)*cosine (x false)
  have hf : IntegrableOn f square := (show Continuous f by unfold f cosine; fun_prop).integrableOn_Icc
  have hg : IntegrableOn g square := (show Continuous g by unfold g cosine; fun_prop).integrableOn_Icc
  have hh : IntegrableOn h square := (show Continuous h by unfold h cosine; fun_prop).integrableOn_Icc
  have h1 : (∫ x in square, f x) = 1/2 := by
    rw [← cos_sq_int]
    simpa only [f,one_int,mul_one] using box_product (fun x => cosine x ^ 2) (fun _ => 1)
  have h2 : (∫ x in square, g x) = 1/2 := by
    rw [← cos_sq_int]
    simpa only [g,one_int,one_mul] using box_product (fun _ => 1) (fun x => cosine x ^ 2)
  have h3 : (∫ x in square, h x) = 0 := by rw [show h = _ from rfl,box_product,cos_int,mul_zero]
  have he (x : X) : mode x ^ 2 = 2 * (f x + g x + 2*h x) := by
    rw [mode,mul_pow,Real.sq_sqrt (by norm_num)]
    unfold f g h
    ring
  simp only [he]
  rw [integral_const_mul,integral_add (f:=fun x => f x + g x) (hf.add hg) (hh.const_mul _),integral_add hf hg,
    integral_const_mul,h1,h2,h3]
  norm_num

theorem flip (r : ℝ) : cosine (1-r) = -cosine r := by
  simp [cosine,mul_sub,cos_pi_sub]

theorem diagonal {x : X} (hx : x true+x false=1) : mode x = 0 := by
  rw [mode,show x true = 1-x false by linarith,flip,neg_add_cancel,mul_zero]

theorem subset : region ⊆ square := by
  rintro x ⟨h0,h1⟩
  refine ⟨h0,?_⟩
  have h2 : 0 ≤ x true := h0 true
  have h3 : 0 ≤ x false := h0 false
  intro i
  cases i <;> simp only [Pi.one_apply] <;> linarith

theorem mode_reflect (x : X) :
    region.indicator (fun x => mode x^2) x +
    region.indicator (fun x => mode x^2) (1-x) = square.indicator (fun x => mode x^2) x := by
  have hn : 1-x ∈ region ↔ x ≤ 1 ∧ 1 ≤ x true + x false := by
    simp only [region,mem_setOf,sub_nonneg,Pi.sub_apply,Pi.one_apply]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  have he : mode (1-x) = -mode x := by simp [mode,flip]; ring
  by_cases hx : x ∈ square
  · rw [indicator_of_mem hx]
    rcases lt_trichotomy (x true+x false) 1 with h|h|h
    · simp [show x ∈ region from ⟨hx.1,h.le⟩,hn,h.not_ge]
    · simp [show x ∈ region from ⟨hx.1,h.le⟩,hn,h.ge,hx.2,he,diagonal h]
    · have h' : x ∉ region := fun hh => h.not_ge hh.2
      simp [h',hn,hx.2,h.le,he]
  have h' : 1-x ∉ region := fun h =>
    hx ⟨sub_nonneg.mp (by simpa using (subset h).2),sub_nonneg.mp h.1⟩
  simp [h',hx,mt (@subset x) hx]


theorem geometry : Joint.Geometry region (1/2) := by
  have he : region = Ici 0 ∩ (fun x : X => x true + x false) ⁻¹' Iic 1 := rfl
  have hc : IsClosed region := by
    rw [he]
    exact isClosed_Ici.inter (isClosed_Iic.preimage (by fun_prop))
  refine ⟨?_,?_,?_,fun _ h i => (subset h).2 i,fun _ h => h.1,by norm_num,
    isCompact_Icc.of_isClosed_subset hc subset⟩
  · intro x hx y hy a b ha hb hh
    refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
  · intro x hx y hy h
    exact ⟨hy,(add_le_add (h true) (h false)).trans hx.2⟩
  · exact ⟨fun _ => by exact (show (0:ℝ) ≤ 1/2 by norm_num),by norm_num⟩

theorem mode_unit : (∫ x in region, mode x ^ 2) = 1 := by
  let f := region.indicator (fun x => mode x^2)
  have hf : Integrable f volume := ((mode_cont.pow 2).continuousOn.integrableOn_compact
    geometry.compact).integrable_indicator geometry.compact.measurableSet
  have hi : Integrable (fun x => f (1-x)) volume := hf.comp_sub_left 1
  have he : (∫ x, f x + f (1-x)) = 2 := by
    refine (integral_congr_ae (Eventually.of_forall mode_reflect)).trans ?_
    rw [integral_indicator (show MeasurableSet square from measurableSet_Icc),square_int]
  rw [integral_add hf hi,integral_sub_left_eq_self f volume 1] at he
  rw [← integral_indicator geometry.compact.measurableSet]
  change (∫ x, f x) = 1
  linarith

theorem face_scalar : (∫ x in Icc (0:ℝ) 1, (√2 * (1+cosine x))^2) = 3 := by
  have hc : Continuous cosine := by unfold cosine; fun_prop
  have hf : IntegrableOn (fun _ => (1:ℝ)) (Icc (0:ℝ) 1) volume :=
    continuous_const.integrableOn_Icc
  have hg : IntegrableOn (fun x => 2 * cosine x) (Icc (0:ℝ) 1) volume :=
    (continuous_const.mul hc).integrableOn_Icc
  have he (x : ℝ) : (√2 * (1+cosine x))^2 = 2 * (1 + 2*cosine x + cosine x ^ 2) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  simp only [he]
  rw [integral_const_mul,integral_add (f:=fun x => 1 + 2*cosine x) (hf.add hg)
    ((hc.pow 2).integrableOn_Icc),integral_add hf hg,integral_const_mul,cos_int,cos_sq_int,
    one_int]
  norm_num

end RenewableSelfRevision.Placement.Tri
