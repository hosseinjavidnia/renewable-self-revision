import RenewableSelfRevision.Placement.Model

/-! The cut-off smooth mode defines an actual admissible Sobolev function
and satisfies the eigenvalue equation against every admissible test. -/
noncomputable section
namespace RenewableSelfRevision.Placement.Wave
open Set MeasureTheory Filter Energy TraceFace
open scoped Classical RealInnerProductSpace ContDiff

variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)} {γ : ℝ} {v : ι → ℝ} {b : ℝ}
    (W : Wave G v b) (hg : Joint.Geometry G γ) (i : ι)

theorem grad :
    (coord i).Grad (clip hg.compact W.wc) (clip hg.compact (W.dc i)) := by
  apply grad_of_distribution i (integrable_cut _ (clip_support hg.compact W.wc) hg.compact)
    ((clip_support hg.compact W.wc).mono (fun x hx => hg.nn x hx))
    ((clip_support hg.compact (W.dc i)).mono (fun x hx => hg.nn x hx))
  intro φ h
  let ψ := fun x => fderiv ℝ φ x (Pi.single i 1)
  have hc : Continuous ψ := (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun x => φ x * G.indicator (W.d i) x) volume :=
    (h.1.continuous.memLp_of_hasCompactSupport (p:=2) h.2.1).integrable_mul
      (clip_mem hg.compact (W.dc i))
  have hi' : Integrable (fun x => ψ x * G.indicator W.w x) volume :=
    (hc.memLp_of_hasCompactSupport (p:=2) (h.2.1.fderiv_apply ℝ _)).integrable_mul
      (clip_mem hg.compact W.wc)
  have hh : (∫ x, φ x * G.indicator (W.d i) x) = -(∫ x, ψ x * G.indicator W.w x) := by
    rw [split_integral i hi,split_integral i hi',← integral_neg]
    exact integral_congr_ae (Eventually.of_forall (W.pair_zero i h))
  refine Eq.trans ?_ (hh.trans (congrArg Neg.neg ?_))
  · exact integral_congr_ae ((clip_ae hg.compact (W.dc i)).mono fun x he =>
      congrArg (φ x * ·) he)
  · exact integral_congr_ae ((clip_ae hg.compact W.wc).mono fun x he =>
      congrArg (ψ x * ·) he.symm)

def trial : Trial G where
  amp := clip hg.compact W.wc
  diff i := clip hg.compact (W.dc i)
  support := clip_support hg.compact W.wc
  nn := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [clip_ae hg.compact W.wc] with x hx
    by_cases h : x ∈ G
    · rw [hx,indicator_of_mem h]; exact W.nonnegative _ h
    rw [hx,indicator_of_notMem h]
    exact le_rfl
  unit := by
    have hu : ‖clip hg.compact W.wc‖^2 = 1 := by
      rw [Energy.norm_sq,← W.unit,← integral_indicator hg.compact.measurableSet]
      apply integral_congr_ae
      filter_upwards [clip_ae hg.compact W.wc] with x hx
      by_cases h : x ∈ G <;> simp [hx,h]
    nlinarith [norm_nonneg (clip hg.compact W.wc)]
  deriv := W.grad hg

theorem amp : ⇑(W.trial hg).amp =ᵐ[volume] G.indicator W.w :=
  clip_ae hg.compact W.wc

theorem trace :
    surface (W.trial hg) i = ∫ y in face G i, W.w (put i y 0) ^ 2 := by
  let U := fun y r => G.indicator W.w (put i y r)
  have hu : ∀ᵐ y ∂volume, Represents (W.trial hg) i y (U y) := by
    filter_upwards [slice_ae i (W.amp hg)] with y h
    exact ⟨W.exit_cont i y,h.mono fun _ hr _ => hr⟩
  rw [surface_unique hg (W.trial hg) i U hu]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (face_meas hg i)] with y hy
  exact congrArg (·^2) (indicator_of_mem (show put i y 0 ∈ G from hy) W.w)

theorem pairing (g : Trial G) :
    (∑ i, v i/2 * ⟪(W.trial hg).diff i,g.diff i⟫) = b * ⟪(W.trial hg).amp,g.amp⟫ := by
  have hk (i : ι) := ray_slices hg g i (W.dc i) (W.kc i) (W.dk i) (W.lower i)
  have hi (i : ι) : Integrable
      (fun x => v i/2 * (G.indicator (W.k i) x * g.amp x)) volume :=
    ((clip_mem hg.compact (W.kc i)).integrable_mul (Lp.memLp g.amp)).const_mul _
  calc
    _ = -(∫ x, ∑ i, v i/2 * (G.indicator (W.k i) x * g.amp x)) := by
      rw [integral_finset_sum _ (fun i _ => hi i),← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change v i/2 * ⟪clip hg.compact (W.dc i),g.diff i⟫ = _
      rw [hk,Energy.inner_eq,integral_const_mul,mul_neg]
      congr 2
      exact integral_congr_ae ((clip_ae hg.compact (W.kc i)).mono fun x he =>
        congrArg (· * g.amp x) he)
    _ = _ := by
      rw [Energy.inner_eq,← integral_const_mul,← integral_neg]
      apply integral_congr_ae
      filter_upwards [W.amp hg] with x hx
      by_cases h : x ∈ G
      · simp only [hx,indicator_of_mem h,← mul_assoc,← Finset.sum_mul,W.eigen _ h]
        ring
      simp [hx,h]

theorem cost_eq : cost v (W.trial hg) = b := by
  simpa only [real_inner_self_eq_norm_sq,(W.trial hg).unit,one_pow,mul_one] using
    W.pairing hg (W.trial hg)

end RenewableSelfRevision.Placement.Wave
