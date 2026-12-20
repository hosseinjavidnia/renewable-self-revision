import RenewableSelfRevision.Kinetic.Propagation

/-! A bilinear Volterra identity by Fubini, avoiding any pointwise
derivative assumption on the time-dependent measurable rates. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

variable {S : Type*} [Fintype S] {a b : ℝ} {p q : ℝ → Mat S}

theorem triangle (hab : a ≤ b) (hp : IntervalIntegrable p volume a b)
    (hq : IntervalIntegrable q volume a b) :
    (∫ x in a..b, p x * ∫ y in x..b, q y) = ∫ y in a..b, (∫ x in a..y, p x) * q y := by
  let μ := volume.restrict (Ioc a b)
  let F (x y : ℝ) := if x < y then p x * q y else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) :=
    (hp.1.mul_prod hq.1).indicator (measurableSet_lt measurable_fst measurable_snd)
  have he := integral_integral_swap (f:=F) hi
  rw [integral_of_le hab,integral_of_le hab]
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change p x * (∫ y in x..b, q y) = ∫ y, (Ioi x).indicator (fun y => p x * q y) y ∂μ
    have hu : Ioi x ∩ Ioc a b = Ioc x b := by
      ext y
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩
    rw [MeasureTheory.integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hu,
      integral_of_le hx.2]
    exact (((ContinuousLinearMap.mul ℝ (Mat S)) (p x)).integral_comp_comm
      (IntegrableOn.mono_set hq.1 (Ioc_subset_Ioc_left hx.1.le))).symm
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  change (∫ x, (Iio y).indicator (fun x => p x * q y) x ∂μ) = (∫ x in a..y, p x) * q y
  have hu : Iio y ∩ Ioc a b = Ioo a y := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hy.2⟩⟩
  rw [MeasureTheory.integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,hu,
    setIntegral_congr_set Ioo_ae_eq_Ioc,integral_of_le hy.1.le]
  exact ((ContinuousLinearMap.mul ℝ (Mat S)).flip (q y)).integral_comp_comm
    (IntegrableOn.mono_set hp.1 (Ioc_subset_Ioc_right hy.2))

theorem cancel (hab : a ≤ b) (hp : IntervalIntegrable p volume a b)
    (hq : IntervalIntegrable q volume a b)
    {L R : ℝ → Mat S} (hl : ∀ t ∈ Icc a b, L t = 1 + ∫ x in a..t, p x)
    (hr : ∀ t ∈ Icc a b, R t = 1 + ∫ x in t..b, q x) :
    L b - R a = ∫ u in a..b, p u * R u - L u * q u := by
  have hi := hq
  have hi' : ContinuousOn (fun x => ∫ y in x..b, q y) (uIcc a b) := by
    simp_rw [intervalIntegral.integral_symm (a:=b)]
    exact (continuousOn_primitive_interval' hi (right_mem_uIcc)).neg
  have hc := hp.mul_continuousOn hi'
  have hd := hq.continuousOn_mul (continuousOn_primitive_interval' hp left_mem_uIcc)
  rw [hl b ⟨hab,le_rfl⟩,hr a ⟨le_rfl,hab⟩,add_sub_add_left_eq_sub]
  have he : (∫ x in a..b, p x + p x * (∫ y in x..b, q y) -
      (q x + (∫ y in a..x, p y) * q x)) = (∫ x in a..b, p x * R x - L x * q x) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hab]
    intro x hx
    dsimp only
    rw [hl _ hx,hr _ hx,mul_add,add_mul,mul_one,one_mul]
  rw [←he,intervalIntegral.integral_sub (hp.add hc) (hq.add hd),
    intervalIntegral.integral_add hp hc,intervalIntegral.integral_add hq hd,
    triangle hab hp hq,add_sub_add_right_eq_sub]

end RenewableSelfRevision.Kinetic
