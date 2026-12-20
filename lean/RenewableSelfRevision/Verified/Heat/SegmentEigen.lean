import RenewableSelfRevision.Verified.Heat.SegmentModes
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory ProbabilityTheory Filter Set Topology Real

variable {L D : ℝ} (h : 0 < L)

theorem oscillator {u v : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ContinuousOn u (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (du : ∀ x ∈ Ico 0 L, HasDerivWithinAt u (v x) (Ici x) x)
    (dv : ∀ x ∈ Ico 0 L, HasDerivWithinAt v (-a*u x) (Ici x) x)
    (h0 : u 0 = 0) (k0 : v 0 = 0) :
    (∀ x ∈ Icc 0 L, u x = 0) ∧ (∀ x ∈ Icc 0 L, v x = 0) := by
  let energy (x : ℝ) := a*(u x)^2+(v x)^2
  have hc : ContinuousOn energy (Icc 0 L) :=
    (continuousOn_const.mul (hu.pow 2)).add (hv.pow 2)
  have he (x : ℝ) (hx : x ∈ Ico 0 L) : HasDerivWithinAt energy 0 (Ici x) x := by
    convert (((du x hx).fun_pow 2).const_mul a).add ((dv x hx).fun_pow 2) using 1
    norm_num
    ring
  have hz (x : ℝ) (hx : x ∈ Icc 0 L) : v x = 0 := by
    have H := constant_of_has_deriv_right_zero hc he x hx
    simp only [energy,h0,k0,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at H
    nlinarith [mul_nonneg ha (sq_nonneg (u x))]
  refine ⟨fun x hx => (constant_of_has_deriv_right_zero hu ?_ x hx).trans h0,hz⟩
  intro t ht
  simpa only [hz t ⟨ht.1,ht.2.le⟩] using du t ht

/-- All classical Neumann eigenfunctions, including the zero mode. The
right derivatives on the half-open interval suffice for the reduction. -/
theorem segment_generator (hd : 0 < D) {lam : ℝ} (hl : 0 ≤ lam)
    {f : Data L} {u v : ℝ → ℝ} (hf : ∀ x : Segment L, f x = u x)
    (hu : ContinuousOn u (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (du : ∀ x ∈ Ico 0 L, HasDerivWithinAt u (v x) (Ici x) x)
    (dv : ∀ x ∈ Ico 0 L, HasDerivWithinAt v (-lam*u x) (Ici x) x)
    (k0 : v 0 = 0) (kL : v L = 0) :
    (intervalHeat h hd).Generator f ((-(D*lam)) • f) := by
  let k := √lam
  have hk : k^2 = lam := Real.sq_sqrt hl
  let p (x : ℝ) := u x - u 0*cos (k*x)
  let q (x : ℝ) := v x + u 0*k*sin (k*x)
  have dp (x : ℝ) (hx : x ∈ Ico 0 L) : HasDerivWithinAt p (q x) (Ici x) x := by
    convert (du x hx).sub (((((hasDerivAt_id' x).const_mul k).cos).const_mul (u 0)).hasDerivWithinAt) using 1
    unfold q
    ring
  have dq (x : ℝ) (hx : x ∈ Ico 0 L) : HasDerivWithinAt q (-lam*p x) (Ici x) x := by
    convert (dv x hx).add (((((hasDerivAt_id' x).const_mul k).sin).const_mul (u 0*k)).hasDerivWithinAt) using 1
    unfold p
    rw [← hk]
    ring
  have both := oscillator hl (hu.sub (show ContinuousOn (fun x => u 0*cos (k*x)) _ by fun_prop))
    (hv.add (show ContinuousOn (fun x => u 0*k*sin (k*x)) _ by fun_prop)) dp dq
    (by simp) (by simp [k0])
  have form (x : Segment L) : f x = u 0*cos (k*x) := (hf x).trans
    (sub_eq_zero.mp (both.1 x x.property))
  have hend := both.2 L (right_mem_Icc.mpr h.le)
  rw [kL,zero_add] at hend
  by_cases hz : u 0 = 0
  · have hf0 : f = 0 := by ext x; simp [form x,hz]
    rw [hf0,smul_zero]
    simp only [Heat.Generator,map_zero]
    exact (hasDerivAt_const (0:ℝ) (0:Data L)).hasDerivWithinAt
  have hsin : sin (k*L) = 0 := by
    by_cases hz' : k = 0
    · simp [hz']
    exact (mul_eq_zero.mp hend).resolve_left (mul_ne_zero hz hz')
  rw [← hk]
  exact mode_generator h hd hsin form

end RenewableSelfRevision.Neumann

