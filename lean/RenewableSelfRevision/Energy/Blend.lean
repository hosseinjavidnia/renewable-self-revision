import RenewableSelfRevision.Energy.Form
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f g : Space ι)

def combine (a b x y : ℝ) := √(a*x^2+b*y^2)

include ha hb in
theorem combine_sq (x y : ℝ) :
    combine a b x y ^ 2 = a*x^2+b*y^2 := sq_sqrt (by positivity)

include ha hb in
theorem combine_dist (x y z w : ℝ) :
    (combine a b x y-combine a b z w)^2 ≤ a*(x-z)^2+b*(y-w)^2 := by
  have hh : a*x*z+b*y*w ≤ combine a b x y * combine a b z w := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    rw [mul_pow,combine_sq ha hb,combine_sq ha hb]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x*w-y*z))]
  nlinarith [combine_sq ha hb x y,combine_sq ha hb z w]

include ha hb in
theorem combine_mem : MemLp (fun x => combine a b (f x) (g x)) 2 volume := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  rw [memLp_two_iff_integrable_sq (by unfold combine; fun_prop)]
  simp_rw [combine_sq ha hb]
  exact ((Lp.memLp f).integrable_sq.const_mul a).add ((Lp.memLp g).integrable_sq.const_mul b)

def blend (ha : 0 ≤ a) (hb : 0 ≤ b) (f g : Space ι) :=
  (combine_mem ha hb f g).toLp _

theorem blend_ae :
    ⇑(blend ha hb f g) =ᵐ[volume] fun x => combine a b (f x) (g x) :=
  (combine_mem ha hb f g).coeFn_toLp

theorem blend_nn : 0 ≤ blend ha hb f g := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [blend_ae ha hb f g] with x hx
  rw [hx]
  exact sqrt_nonneg _

theorem blend_supported (hf : supported G f) (hg : supported G g) :
    supported G (blend ha hb f g) := by
  filter_upwards [blend_ae ha hb f g,hf,hg] with x hx hf' hg' h
  simp [hx,hf' h,hg' h,combine]

theorem blend_norm : ‖blend ha hb f g‖ ^ 2 = a*‖f‖^2+b*‖g‖^2 := by
  rw [norm_sq,norm_sq,norm_sq,← integral_const_mul,← integral_const_mul,
    ← integral_add ((Lp.memLp f).integrable_sq.const_mul a)
      ((Lp.memLp g).integrable_sq.const_mul b)]
  apply integral_congr_ae
  filter_upwards [blend_ae ha hb f g] with x hx
  rw [hx,combine_sq ha hb]

theorem blend_wall (hG : MeasurableSet G) :
    ‖mask hG (blend ha hb f g)‖^2 = a*‖mask hG f‖^2 + b*‖mask hG g‖^2 := by
  rw [mask_sq,mask_sq,mask_sq,← integral_const_mul,← integral_const_mul,
    ← integral_add ((Lp.memLp f).integrable_sq.integrableOn.const_mul a)
      ((Lp.memLp g).integrable_sq.integrableOn.const_mul b)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=G) (blend_ae ha hb f g)] with x hx
  rw [hx,combine_sq ha hb]

theorem blend_ahead (v : ι → ℝ) :
    ‖ahead v (blend ha hb f g)-blend ha hb f g‖^2 ≤
      a*‖ahead v f-f‖^2 + b*‖ahead v g-g‖^2 := by
  let k := blend ha hb f g
  rw [norm_sq,norm_sq,norm_sq,← integral_const_mul,← integral_const_mul,
    ← integral_add ((Lp.memLp (ahead v f-f)).integrable_sq.const_mul a)
      ((Lp.memLp (ahead v g-g)).integrable_sq.const_mul b)]
  refine integral_mono_ae (Lp.memLp _).integrable_sq
    (((Lp.memLp (ahead v f-f)).integrable_sq.const_mul a).add
      ((Lp.memLp (ahead v g-g)).integrable_sq.const_mul b)) ?_
  filter_upwards [Lp.coeFn_sub (ahead v k) k,Lp.coeFn_sub (ahead v f) f,
    Lp.coeFn_sub (ahead v g) g,ahead_ae v k,ahead_ae v f,ahead_ae v g,
    blend_ae ha hb f g,ae_add v (blend_ae ha hb f g)] with x hk hf hg he he' he'' hl hr
  rw [hk,hf,hg,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,he,he',he'']
  by_cases hx : 0 ≤ x
  · rw [if_pos hx,if_pos hx,if_pos hx,hl,hr]
    exact combine_dist ha hb .. 
  · simp [hx]

end RenewableSelfRevision.Energy
