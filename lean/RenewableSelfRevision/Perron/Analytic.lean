import RenewableSelfRevision.Perron.Tilt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Local analytic solution for the relative logarithmic Perron vector. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Filter Finset
open scoped Topology
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (P : Block S A) (Y : S → A → ℝ)
  (o : S)

def coordinates (z : ℝ × (S → ℝ)) : ℝ × (S → ℝ) :=
  (z.1, fun i => z.2 i + z.2 o - P.logRow Y z.1 z.2 i)

@[simp] theorem coordinates_zero : P.coordinates Y o 0 = 0 := by
  ext <;> simp [coordinates, logRow, P.eigen.law.total]

def evalRow (j : S) : (ℝ × (S → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (S → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (S → ℝ))

theorem coordinates_analytic : AnalyticAt ℝ (P.coordinates Y o) 0 := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ (S → ℝ)).analyticAt 0
  have hg (j : S) := (evalRow j).analyticAt 0
  apply AnalyticAt.prod
  · exact hf
  · apply analyticAt_pi_iff.mpr
    intro i
    apply AnalyticAt.sub
    · exact (hg i).add (hg o)
    · unfold logRow
      apply AnalyticAt.comp' (analyticAt_log ?_)
      · apply Finset.analyticAt_fun_sum
        intro a _
        apply AnalyticAt.mul analyticAt_const
        exact ((hf.mul analyticAt_const).add (hg (P.dest i a))).rexp'
      · simp [P.eigen.law.total]

theorem logRow_derivative (w : ℝ × (S → ℝ)) (i : S) :
    HasDerivAt (fun t : ℝ => P.logRow Y (t * w.1) (t • w.2) i)
      (w.1 * (P.eigen.law.row Y i) + P.eigen.law.avg w.2 i) 0 := by
  let Q := P.eigen.law
  let f (a : A) (t : ℝ) := Q.p i a * Real.exp (t*w.1 * Y i a + t * w.2 (P.dest i a))
  have hd (a : A) (_ : a ∈ univ) :
      HasDerivAt (f a) (Q.p i a * (w.1 * Y i a + w.2 (P.dest i a))) 0 := by
    have d := hasDerivAt_id' (0 : ℝ)
    simpa [f] using (((d.mul_const w.1).mul_const (Y i a)).add
      (d.mul_const (w.2 (P.dest i a)))).exp.const_mul (Q.p i a)
  have he : ∑ a, f a 0 = 1 := by simp [f,Q.total]
  have h := (HasDerivAt.fun_sum hd).log (by rw [he]; norm_num)
  rw [he, div_one] at h
  simp only [mul_add,sum_add_distrib,mul_left_comm (Q.p i _) w.1, ← mul_sum] at h
  exact h

theorem coordinates_derivative (w : ℝ × (S → ℝ)) :
    fderiv ℝ (P.coordinates Y o) 0 w =
      (w.1, P.eigen.law.anchor o w.2 - w.1 • P.eigen.law.row Y) := by
  have hd : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have hf := (P.coordinates_analytic Y o).hasStrictFDerivAt.hasFDerivAt
  have he := HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf :
    HasFDerivAt (P.coordinates Y o) (fderiv ℝ (P.coordinates Y o) 0) ((0:ℝ) • w)) hd
  refine he.unique ?_
  apply HasDerivAt.prodMk
  · simpa using (hasDerivAt_id' (0:ℝ)).mul_const w.1
  · apply hasDerivAt_pi.mpr
    intro i
    have d := hasDerivAt_id' (0:ℝ)
    have h := ((d.mul_const (w.2 i)).add (d.mul_const (w.2 o))).sub (P.logRow_derivative Y w i)
    simp only [one_mul] at h
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Markov.Law.anchor_eq]
    rw [show w.2 i - P.eigen.law.avg w.2 i + w.2 o - w.1 * P.eigen.law.row Y i =
        w.2 i + w.2 o - (w.1 * P.eigen.law.row Y i + P.eigen.law.avg w.2 i) by ring]
    exact h

theorem coordinates_equiv :
    ∃ e : (ℝ × (S → ℝ)) ≃L[ℝ] (ℝ × (S → ℝ)),
      HasStrictFDerivAt (P.coordinates Y o) (e : _ →L[ℝ] _) 0 ∧
        e.symm (1,0) = (1,P.eigen.law.solve o (P.eigen.law.row Y)) := by
  let D := fderiv ℝ (P.coordinates Y o) 0
  have hb : Function.Bijective D := by
    constructor
    · intro u v huv
      unfold D at huv
      rw [coordinates_derivative,coordinates_derivative,Prod.mk.injEq] at huv
      refine Prod.ext huv.1 ((P.eigen.law.anchor_bijective o).injective ?_)
      rw [huv.1, sub_left_inj] at huv
      exact huv.2
    · intro w
      refine ⟨(w.1,P.eigen.law.solve o (w.2 + w.1 • P.eigen.law.row Y)), ?_⟩
      unfold D
      rw [coordinates_derivative, P.eigen.law.solve_right, add_sub_cancel_right]
  let e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  refine ⟨e, (P.coordinates_analytic Y o).hasStrictFDerivAt, ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  change _ = fderiv ℝ (P.coordinates Y o) 0 _
  rw [coordinates_derivative, P.eigen.law.solve_right, one_smul, sub_self]

theorem pressure_zero_regular : AnalyticAt ℝ (P.pressure Y) 0 ∧
    HasDerivAt (P.pressure Y) (P.localMean Y o) 0 := by
  obtain ⟨e,hd,he⟩ := P.coordinates_equiv Y o
  let f := P.coordinates Y o
  let g := hd.localInverse f e 0
  let j : ℝ →L[ℝ] (ℝ × (S → ℝ)) := ContinuousLinearMap.inl ℝ ℝ (S → ℝ)
  let c := P.pressure Y 0
  have h0 := P.coordinates_zero Y o
  have hg : AnalyticAt ℝ g (f 0) :=
    (hd.toOpenPartialHomeomorph f).analyticAt_symm' (i := e)
      hd.mem_toOpenPartialHomeomorph_source (P.coordinates_analytic Y o) hd.hasFDerivAt.fderiv
  have hi : ∀ᶠ z in 𝓝 (f 0), f (g z) = z := hd.eventually_right_inverse
  have dg : HasFDerivAt g (e.symm : _ →L[ℝ] _) (f 0) := hd.to_localInverse.hasFDerivAt
  have hj : j 0 = f 0 := by rw [map_zero]; exact h0.symm
  rw [← hj] at hg hi dg
  have eq : P.pressure Y =ᶠ[𝓝 0] fun t => c + evalRow o (g (j t)) := by
    filter_upwards [j.continuous.continuousAt.eventually hi] with t ht
    let u := g (j t)
    have h1 : u.1 = t := congrArg Prod.fst ht
    have h2 : (fun i => u.2 i + u.2 o - P.logRow Y u.1 u.2 i) = 0 := congrArg Prod.snd ht
    apply P.pressure_from_rows Y o t u.2
    intro i
    rw [h1] at h2
    exact (sub_eq_zero.mp (congrFun h2 i)).symm
  constructor
  · refine AnalyticAt.congr ?_ eq.symm
    exact analyticAt_const.add (((evalRow o).analyticAt _).comp' (hg.comp' (j.analyticAt 0)))
  · have dj : HasDerivAt j (1,0) 0 := by
      convert j.hasFDerivAt.hasDerivAt using 1
    have h := (evalRow o).hasFDerivAt.comp_hasDerivAt 0 (dg.comp_hasDerivAt 0 dj)
    change HasDerivAt _ (evalRow o (e.symm (1,0))) 0 at h
    rw [he] at h
    exact (h.const_add c).congr_of_eventuallyEq eq

/-- No aperiodicity is needed. The derivative is the stationary edge mean at the
tilted law, independent of the anchor used to solve the Poisson equation. -/
theorem pressure_regular (s : ℝ) :
    AnalyticAt ℝ (P.pressure Y) s ∧
    HasDerivAt (P.pressure Y) ((P.tilt Y s).localMean Y o) s := by
  obtain ⟨ha,hd⟩ := (P.tilt Y s).pressure_zero_regular Y o
  have he : P.pressure Y = (P.tilt Y s).pressure Y ∘ fun t => t-s := by
    funext t
    simp [pressure_add]
  rw [he]
  have z : ((fun t => t-s) : ℝ → ℝ) s = 0 := sub_self _
  rw [← z] at ha hd
  refine ⟨ha.comp (f := fun t => t-s) (analyticAt_id.sub analyticAt_const),?_⟩
  simpa only [mul_one] using hd.comp (h := fun t => t-s) s ((hasDerivAt_id' s).sub_const s)

theorem pressure_continuous : Continuous (P.pressure Y) := by
  obtain ⟨i⟩ := ‹Nonempty S›
  exact continuous_iff_continuousAt.mpr fun s => (P.pressure_regular Y i s).1.continuousAt

end RenewableSelfRevision.Perron.Block
