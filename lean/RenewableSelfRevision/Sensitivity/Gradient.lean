import RenewableSelfRevision.Joint.Weights
import RenewableSelfRevision.Perron.Analytic

/-! Fréchet derivative in simultaneous prices for vector marks. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (M : Block S A) (J : S → A → V) (t : V →L[ℝ] ℝ) (o : S)

def markPrice (i : S) (a : A) := t (J i a)
def logPrice := log (biased M J t).eigen.root

theorem price_shift (u : V →L[ℝ] ℝ) (s : ℝ) :
    logPrice M J (t+s • u) = (biased M J t).pressure (markPrice J u) s := by
  have he : biased M J (t+s • u) = (biased M J t).tilt (markPrice J u) s := by
    simp [biased,tilt,markPrice,exp_add,mul_assoc]
  rw [logPrice,he,pressure]

theorem projected_mean :
    M.localMean (markPrice J t) o = t (M.eigen.law.center o (M.eigen.law.row J)) := by
  rw [localMean,M.eigen.law.mean_weight]
  simp [center,row,markPrice,map_sum]

abbrev Price (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def system (z : Price V × (S → ℝ)) : Price V × (S → ℝ) :=
  (z.1,fun i => z.2 i + z.2 o - M.logRow (markPrice J z.1) 1 z.2 i)

@[simp] theorem system_zero : system M J o 0 = 0 := by
  ext <;> simp [system,logRow,markPrice,M.eigen.law.total]

def eval (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (j : S) :
    (Price V × (S → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (S → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (Price V) (S → ℝ))

theorem system_analytic : AnalyticAt ℝ (system M J o) 0 := by
  have hf := (ContinuousLinearMap.fst ℝ (Price V) (S → ℝ)).analyticAt 0
  have hg (j : S) := (eval V j).analyticAt 0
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
        apply AnalyticAt.rexp'
        apply AnalyticAt.add
        · apply AnalyticAt.mul analyticAt_const
          exact ((ContinuousLinearMap.apply ℝ ℝ (J i a)).comp
            (ContinuousLinearMap.fst ℝ (Price V) (S → ℝ))).analyticAt 0
        · exact hg _
      · simp [markPrice,M.eigen.law.total]

theorem system_derivative (w : Price V × (S → ℝ)) :
    fderiv ℝ (system M J o) 0 w =
      (w.1,M.eigen.law.anchor o w.2 - M.eigen.law.row (markPrice J w.1)) := by
  have hd : HasDerivAt (fun s : ℝ => s • w) w 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have hf := (system_analytic M J o).hasStrictFDerivAt.hasFDerivAt
  have he := HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf :
    HasFDerivAt (system M J o) (fderiv ℝ (system M J o) 0) ((0:ℝ) • w)) hd
  refine he.unique ?_
  apply HasDerivAt.prodMk
  · simpa using (hasDerivAt_id' (0:ℝ)).smul_const w.1
  · apply hasDerivAt_pi.mpr
    intro i
    have d := hasDerivAt_id' (0:ℝ)
    have h := ((d.mul_const (w.2 i)).add (d.mul_const (w.2 o))).sub
      (M.logRow_derivative (markPrice J w.1) (1,w.2) i)
    simp only [one_mul,mul_one] at h
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.sub_apply,anchor_eq]
    rw [show w.2 i - M.eigen.law.avg w.2 i + w.2 o - M.eigen.law.row (markPrice J w.1) i =
        w.2 i + w.2 o - (M.eigen.law.row (markPrice J w.1) i + M.eigen.law.avg w.2 i) by ring]
    simpa only [logRow,markPrice,ContinuousLinearMap.smul_apply,smul_eq_mul,one_mul] using h

variable [FiniteDimensional ℝ V]

theorem system_equiv :
    ∃ e : (Price V × (S → ℝ)) ≃L[ℝ] (Price V × (S → ℝ)),
      HasStrictFDerivAt (system M J o) (e : _ →L[ℝ] _) 0 := by
  let D := fderiv ℝ (system M J o) 0
  have hb : Function.Bijective D := by
    constructor
    · intro u v huv
      unfold D at huv
      rw [system_derivative,system_derivative,Prod.mk.injEq] at huv
      refine Prod.ext huv.1 ((M.eigen.law.anchor_bijective o).injective ?_)
      rw [huv.1, sub_left_inj] at huv
      exact huv.2
    · intro w
      refine ⟨(w.1,M.eigen.law.solve o (w.2 + M.eigen.law.row (markPrice J w.1))), ?_⟩
      unfold D
      rw [system_derivative,M.eigen.law.solve_right,add_sub_cancel_right]
  let e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  exact ⟨e,(system_analytic M J o).hasStrictFDerivAt⟩

theorem price_analytic_zero : AnalyticAt ℝ (logPrice M J) 0 := by
  obtain ⟨o⟩ := ‹Nonempty S›
  obtain ⟨e,hd⟩ := system_equiv M J o
  let f := system M J o
  let g := hd.localInverse f e 0
  let j : Price V →L[ℝ] (Price V × (S → ℝ)) := ContinuousLinearMap.inl ℝ (Price V) (S → ℝ)
  let c := log M.eigen.root
  have hg : AnalyticAt ℝ g (f 0) :=
    (hd.toOpenPartialHomeomorph f).analyticAt_symm' (i := e)
      hd.mem_toOpenPartialHomeomorph_source (system_analytic M J o) hd.hasFDerivAt.fderiv
  have hi : ∀ᶠ z in 𝓝 (f 0), f (g z) = z := hd.eventually_right_inverse
  have hj : j 0 = f 0 := by rw [map_zero]; exact (system_zero M J o).symm
  rw [← hj] at hg hi
  have eq : logPrice M J =ᶠ[𝓝 0] fun s => c + eval V o (g (j s)) := by
    filter_upwards [j.continuous.continuousAt.eventually hi] with s hs
    let u := g (j s)
    have h1 : u.1 = s := congrArg Prod.fst hs
    have h2 : (fun i => u.2 i + u.2 o - M.logRow (markPrice J u.1) 1 u.2 i) = 0 := congrArg Prod.snd hs
    change M.pressure (markPrice J s) 1 = log M.eigen.root + u.2 o
    rw [← M.pressure_zero (markPrice J s)]
    apply M.pressure_from_rows (markPrice J s) o 1 u.2
    intro i
    rw [h1] at h2
    exact (sub_eq_zero.mp (congrFun h2 i)).symm
  refine AnalyticAt.congr ?_ eq.symm
  exact analyticAt_const.add (((eval V o).analyticAt _).comp' (hg.comp' (j.analyticAt 0)))

theorem price_analytic : AnalyticAt ℝ (logPrice M J) t := by
  have he : logPrice M J = logPrice (biased M J t) J ∘ fun s => s-t := by
    funext s
    have h := price_shift M J t (s-t) 1
    rw [one_smul,add_sub_cancel] at h
    exact h
  have h := price_analytic_zero (biased M J t) J
  rw [he]
  rw [← sub_self t] at h
  exact h.comp (f := fun s => s-t) (analyticAt_id.sub analyticAt_const)

theorem price_derivative :
    HasFDerivAt (fun s => log (biased M J s).eigen.root)
      (ContinuousLinearMap.apply ℝ ℝ
        ((biased M J t).eigen.law.center o ((biased M J t).eigen.law.row J))) t := by
  have h := (price_analytic M J t).hasStrictFDerivAt.hasFDerivAt
  have he : fderiv ℝ (logPrice M J) t = ContinuousLinearMap.apply ℝ ℝ
      ((biased M J t).eigen.law.center o ((biased M J t).eigen.law.row J)) := by
    apply ContinuousLinearMap.ext
    intro u
    have hd : HasDerivAt (fun s : ℝ => t+s • u) u 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add t
    have hh := HasFDerivAt.comp_hasDerivAt 0 (by simpa using h :
      HasFDerivAt (logPrice M J) (fderiv ℝ (logPrice M J) t) (t + (0:ℝ) • u)) hd
    refine hh.unique ?_
    have hf := ((biased M J t).pressure_zero_regular (markPrice J u) o).2
    rw [projected_mean] at hf
    exact hf.congr_of_eventuallyEq (Eventually.of_forall fun s => price_shift M J t u s)
  rw [← he]
  exact h

end RenewableSelfRevision.Joint
