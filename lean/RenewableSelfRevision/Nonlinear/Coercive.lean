import RenewableSelfRevision.Nonlinear.Residual

/-! Quadratic coercivity from one drift comparison. There is no loss
proportional to time from conditioning on a collection of chords. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real Filter Topology
open scoped NNReal Classical
variable {κ ι E V : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ))
  (P : V →ₗ[ℝ] (E →L[ℝ] ℝ)) (hs : Function.Surjective (X.comp L))
  (hr : ResidualRank L X P)

include hs hr in
theorem residual_gap :
    ∃ t : ℝ, 0 < t ∧ ∀ z, ∃ f, drift (X.comp L) f = X (drift L (P z)) ∧
      t*‖z‖^2 ≤ (energy L (P z):ℝ) - (1+t)*(energy (X.comp L) f:ℝ) := by
  obtain ⟨A,hA⟩ := inverse_exists _ hs
  let f (z : V) := A (X (drift L (P z)))
  have hp := P.continuous_of_finiteDimensional
  have hf : Continuous f := A.continuous.comp
    (X.continuous.comp ((continuous_drift L).comp hp))
  have he (r : ℝ) (z : V) : f (r • z) = r • f z := by
    unfold f
    rw [map_smul,scalar_drift,map_smul,map_smul]
  obtain ⟨t,ht,hu⟩ := quadratic_gap ((continuous_energy (X.comp L)).comp hf)
    ((continuous_energy L).comp hp)
    (fun r z => by simp only [Function.comp_apply,he,scalar_energy])
    (fun r z => by simp only [Function.comp_apply,map_smul,scalar_energy])
    (fun z hz => residual_pos L X P hr hz _ (hA _))
  exact ⟨t,ht,fun z => ⟨f z,hA _,hu z⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (hb : LipschitzWith K b) (ho : Ordered b) (hg : Domain G)
include hs hb ho hg

theorem pressure_estimate (g : E →L[ℝ] ℝ) (f : (κ → ℝ) →L[ℝ] ℝ)
    (hf : drift (X.comp L) f = X (drift L g)) {t : ℝ} (ht : 0 < t) :
    ((energy L g:ℝ) - (1+t)*(energy (X.comp L) f:ℝ))/2 -
      (1+t)/t * loss (X.comp L) b G ≤ pressure L X b G g := by
  let m := X (drift L g)
  have hc : Change (X.comp L) (plus b m) b G (energy (X.comp L) f:ℝ) := by
    intro x _
    exact ⟨f,by simpa [plus,m] using hf,le_rfl⟩
  have h := loss_compare _ hs hb ho hg (plus_lipschitz hb _) (ordered_plus hb ho _) hc.symm
    (lt_add_of_pos_right _ ht)
  rw [pressure_identity L X hs hb ho hg]
  unfold m at h
  field_simp at h ⊢
  linarith

include hr

omit hg in
theorem coercive :
    ∃ t : ℝ, 0 < t ∧ ∀ {G : Set (κ → ℝ)}, Domain G → ∀ z,
      t*‖z‖^2/2 - (1+t)/t * loss (X.comp L) b G ≤ pressure L X b G (P z) := by
  obtain ⟨t,ht,hu⟩ := residual_gap L X P hs hr
  refine ⟨t,ht,?_⟩
  intro G hg z
  obtain ⟨f,hf,he⟩ := hu z
  exact le_trans (sub_le_sub_right (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2)) _)
    (pressure_estimate L X hs hb ho hg _ f hf ht)

theorem coercive_uniform :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ᶠ a : ℝ in 𝓝 1, ∀ z,
      c*‖z‖^2-R ≤ pressure L X b (Upper.dilate a G) (P z) := by
  obtain ⟨t,ht,hu⟩ := coercive L X P hs hr hb ho
  have hl := loss_nonneg _ hs hb ho hg
  have he : ContinuousAt (fun a : ℝ => loss (X.comp L) b (Upper.dilate a G)) 1 := by
    have h := (loss_joint _ hs hg hb ho one_pos 0).comp (x:=(1:ℝ))
      (f := fun a => (a,0)) (continuous_id.prodMk continuous_const).continuousAt
    simpa [Function.comp_def,show plus b 0 = b from funext fun _ => add_zero _] using h
  refine ⟨t/2,(1+t)/t * (loss (X.comp L) b G+1),by positivity,by positivity,?_⟩
  have hl' : loss (X.comp L) b (Upper.dilate 1 G) < loss (X.comp L) b G + 1 := by
    simp [Upper.dilate]
  filter_upwards [eventually_gt_nhds one_pos,he.eventually_lt continuousAt_const hl'] with a ha hu'
  intro z
  refine le_trans ?_ (hu (hg.dilate ha) z)
  linarith [mul_le_mul_of_nonneg_left hu'.le (show 0 ≤ (1+t)/t by positivity)]

end RenewableSelfRevision.Nonlinear
