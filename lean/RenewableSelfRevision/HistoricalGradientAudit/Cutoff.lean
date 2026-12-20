import RenewableSelfRevision.HistoricalGradientAudit.Gram
import RenewableSelfRevision.HistoricalFormation.Action

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open Module Real Finset
open scoped RealInnerProductSpace
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
variable {J K : E →L[ℝ] Y} {γ δ r : ℝ}

def Gap (J : E →L[ℝ] Y) (γ : ℝ) :=
  ∀ i, 0 < magnitude J i → γ ≤ magnitude J i

theorem activeLower {u : E} (h : Gap J γ) (hγ : 0 ≤ γ) (hu : u ∈ band J 0) :
    γ*‖u‖ ≤ ‖J u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [expansion J,mul_pow,mass J u,mul_sum]
  apply sum_le_sum
  intro i _
  rcases le_or_gt (magnitude J i) 0 with hi|hi
  · rw [smallCoeff J hu hi]
    simp
  have := h i hi
  gcongr

theorem nesting (K : E →L[ℝ] Y) (hr : δ ≤ r) : band K r ≤ band K δ :=
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_le_of_lt hr hi)

/-- The empirical cut can move anywhere from the error radius to just below the next
    guaranteed large singular value. Works with a zero-dimensional high or low subspace. -/
theorem rankCut (he : ‖J-K‖ ≤ δ) (hg : Gap J γ) (hm : δ ≤ r) (ht : δ+r < γ) :
    finrank ℝ (band K r) = finrank ℝ (LinearMap.range J.toLinearMap) := by
  have hd := (norm_nonneg _).trans he
  rw [← rank]
  apply le_antisymm
  · apply HistoricalFormation.dimension
    intro x hx hy
    by_contra hn
    rw [nullspace] at hy
    have hu := (J-K).le_of_opNorm_le he x
    rw [ContinuousLinearMap.sub_apply,show J x = 0 from hy,zero_sub,norm_neg] at hu
    exact (large K (hd.trans hm) hx hn).not_ge
      (hu.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  apply HistoricalFormation.dimension
  intro x hx hy
  by_contra hn
  have hu := (J-K).le_of_opNorm_le he x
  rw [ContinuousLinearMap.sub_apply] at hu
  have hl := activeLower hg (by linarith) hx
  have hm' := small K (hd.trans hm) hy
  linarith [norm_sub_norm_le (J x) (K x),mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hn)]

theorem sameBand (he : ‖J-K‖ ≤ δ) (hg : Gap J γ) (hm : δ ≤ r) (ht : δ+r < γ) :
    band K r = band K δ := by
  apply Submodule.eq_of_le_of_finrank_le (nesting K hm)
  rw [rankCut he hg le_rfl (by linarith),rankCut he hg hm ht]

theorem separated (he : ‖J-K‖ ≤ δ) (hg : Gap J γ) (i : Fin (finrank ℝ E)) :
    magnitude K i ≤ δ ∨ γ-δ ≤ magnitude K i := by
  by_contra! h
  have hi : axes K i ∈ band K δ := Submodule.subset_span ⟨i,h.1,rfl⟩
  rw [← sameBand he hg h.1.le (by linarith [h.2])] at hi
  have heq := smallCoeff K hi (le_refl (magnitude K i))
  rw [OrthonormalBasis.repr_apply_apply,real_inner_self_eq_norm_sq,
    (axes K).norm_eq_one] at heq
  norm_num at heq

def keep (K : E →L[ℝ] Y) (r : ℝ) := (band K r).starProjection
def gate (K : E →L[ℝ] Y) (r : ℝ) := (band K r)ᗮ.starProjection

omit [FiniteDimensional ℝ Y] in
theorem orthogonal (B : Submodule ℝ E) : Learning.Projector B.starProjection :=
  ⟨fun x => Submodule.starProjection_eq_self_iff.mpr (B.starProjection_apply_mem x),
    B.inner_starProjection_left_eq_right⟩

theorem split (K : E →L[ℝ] Y) (r : ℝ) (x : E) :
    gate K r x = x - keep K r x :=
  Submodule.starProjection_orthogonal_val x

theorem learned (he : ‖J-K‖ ≤ δ) (hg : Gap J γ) (hm : δ ≤ r) (ht : δ+r < γ) :
    finrank ℝ (LinearMap.range (keep K r).toLinearMap) =
      finrank ℝ (LinearMap.range J.toLinearMap) ∧ Learning.Projector (gate K r) ∧
      (∀ x, ‖K (gate K r x)‖ ≤ δ*‖gate K r x‖) ∧
      (∀ x, ‖J (gate K r x)‖ ≤ 2*δ*‖gate K r x‖) := by
  have low (x : E) : ‖K (gate K r x)‖ ≤ δ*‖gate K r x‖ := by
    apply small K ((norm_nonneg _).trans he)
    rw [← sameBand he hg hm ht]
    exact Submodule.starProjection_apply_mem _ _
  refine ⟨?_,orthogonal _,low,fun x => HistoricalFormation.leakage he (low x)⟩
  have hk : LinearMap.range (keep K r).toLinearMap = band K r := Submodule.range_starProjection _
  rw [hk]
  exact rankCut he hg hm ht

theorem buffered {A : E →L[ℝ] Y} {ξ : ℝ} (he : ‖J-K‖ ≤ δ) (ha : ‖K-A‖ ≤ ξ)
    (hg : Gap J γ) (ht : 2*(δ+ξ) < γ) :
    band A (γ/2) = band A (δ+ξ) ∧
    finrank ℝ (band A (γ/2)) = finrank ℝ (LinearMap.range J.toLinearMap) ∧
    (∀ i, magnitude A i ≤ δ+ξ ∨ γ-(δ+ξ) ≤ magnitude A i) ∧
    (∀ x, ‖J (gate A (γ/2) x)‖ ≤ 2*(δ+ξ)*‖gate A (γ/2) x‖) := by
  have h : ‖J-A‖ ≤ δ+ξ := (norm_sub_le_norm_sub_add_norm_sub J K A).trans (add_le_add he ha)
  have hl : δ+ξ ≤ γ/2 := by linarith
  have hu : δ+ξ+γ/2 < γ := by linarith
  exact ⟨sameBand h hg hl hu,rankCut h hg hl hu,separated h hg,(learned h hg hl hu).2.2.2⟩

end RenewableSelfRevision.HistoricalGradientAudit
