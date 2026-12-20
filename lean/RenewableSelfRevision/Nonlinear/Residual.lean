import RenewableSelfRevision.Nonlinear.Uniform

/-! A rank condition on the mark observations restricted to the kernel
of the stock map. The energy gap is the residual mark variance. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real Filter Topology Finset
open scoped NNReal Classical
variable {κ ι E V : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem quadratic_gap [FiniteDimensional ℝ V] {A B : V → ℝ}
    (ha : Continuous A) (hb : Continuous B)
    (hA : ∀ t : ℝ, ∀ v, A (t • v) = t^2*A v)
    (hB : ∀ t : ℝ, ∀ v, B (t • v) = t^2*B v) (hg : ∀ v ≠ 0, A v < B v) :
    ∃ t : ℝ, 0 < t ∧ ∀ v, t*‖v‖^2 ≤ B v - (1+t)*A v := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ Metric.sphere (0:V) 1, t < B v - (1+t)*A v := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro v hv
    have hn : v ≠ 0 := by
      rintro rfl
      simp at hv
    exact continuous_fst.continuousAt.eventually_lt
      ((hb.comp continuous_snd).sub ((continuous_const.add continuous_fst).mul
        (ha.comp continuous_snd))).continuousAt (by simpa using hg v hn)
  obtain ⟨t,ht,hu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,ht,fun v => ?_⟩
  by_cases hv : v = 0
  · have h := hA 0 v
    have k := hB 0 v
    simp [hv] at h k
    simp [hv,h,k]
  have hn := norm_pos_iff.mpr hv
  have hu' := hu (‖v‖⁻¹ • v) (by simp [norm_smul,hn.ne'])
  rw [hB,hA] at hu'
  field_simp at hu'
  exact hu'.le

variable (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ))
  (P : V →ₗ[ℝ] (E →L[ℝ] ℝ))

def ResidualRank :=
  ∀ z, (∀ u, X (L u) = 0 → P z (L u) = 0) → z = 0

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem independent_of_factor {W : Type*} (H : E → W)
    (hs : Function.Surjective (fun u => (X (L u),H (L u))))
    (h : ∀ z : V, z ≠ 0 → ∃ y, ∀ x, H x = y → P z x ≠ 0) : ResidualRank L X P := by
  intro z hz
  by_contra hn
  obtain ⟨y,hy⟩ := h z hn
  obtain ⟨u,hu⟩ := hs (0,y)
  exact hy _ (congrArg Prod.snd hu) (hz u (congrArg Prod.fst hu))

omit [Fintype κ] in
theorem zero_on_support (g : E →L[ℝ] ℝ) (hg : (energy L g:ℝ) = 0) (u : ι → ℝ) :
    g (L u) = 0 := by
  rw [energy_real] at hg
  have he (i : ι) : g (L (Pi.single i 1)) = 0 :=
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hg i (mem_univ i))
  have hz : u = ∑ i, u i • (Pi.single i 1 : ι → ℝ) := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,univ_sum_single]
  rw [hz,map_sum,map_sum]
  exact sum_eq_zero fun _ _ => by rw [map_smul,map_smul,he,smul_zero]

theorem residual_identity (g : E →L[ℝ] ℝ) (f : (κ → ℝ) →L[ℝ] ℝ)
    (hf : drift (X.comp L) f = X (drift L g)) :
    (energy L (g - f.comp X):ℝ) = energy L g - (energy (X.comp L) f:ℝ) := by
  have he := energy_add L g (f.comp X) (-1)
  have he' : (energy L (f.comp X):ℝ) = (energy (X.comp L) f:ℝ) := by rw [energy_real,energy_real]; rfl
  rw [neg_one_smul,←sub_eq_add_neg,ContinuousLinearMap.comp_apply,← hf,← energy_drift,he'] at he
  linarith

theorem residual_pos (hr : ResidualRank L X P) {z : V} (hz : z ≠ 0)
    (f : (κ → ℝ) →L[ℝ] ℝ) (hf : drift (X.comp L) f = X (drift L (P z))) :
    (energy (X.comp L) f:ℝ) < (energy L (P z):ℝ) := by
  rw [← sub_pos,← residual_identity L X _ _ hf]
  refine lt_of_le_of_ne (by positivity) ?_
  intro he
  apply hz
  refine hr z fun u hu => ?_
  have h := zero_on_support L _ he.symm u
  simpa [hu] using h

end RenewableSelfRevision.Nonlinear
