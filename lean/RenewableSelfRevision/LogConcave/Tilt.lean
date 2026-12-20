import RenewableSelfRevision.LogConcave.Closed

/-!
# Linear price weights on finite Gaussian constraints

Every pair (m,v) records the coefficient m of the scalar driver in the linear price
and its displacement direction v. The tilt can be absorbed by translating that driver's
normal law, with a constant multiplier independent of the tested starting point.
-/

namespace RenewableSelfRevision.LogConcave
open Set Filter Topology MeasureTheory ProbabilityTheory

theorem scalar_tilt (m t : ℝ) :
    gaussianPDFReal 0 1 t * Real.exp (m * t) =
      Real.exp (m ^ 2 / 2) * gaussianPDFReal m 1 t := by
  apply Real.log_injOn_pos (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (Real.exp_pos _))
    (mul_pos (Real.exp_pos _) (gaussianPDFReal_pos _ _ _ one_ne_zero))
  rw [Real.log_mul (gaussianPDFReal_pos _ _ _ one_ne_zero).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (gaussianPDFReal_pos _ _ _ one_ne_zero).ne',
    normal_log, normal_log, Real.log_exp, Real.log_exp]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated centered scalar Gaussian integral with the linear price inside. -/
noncomputable def tiltedList : List (ℝ × E) → (E → ℝ) → E → ℝ
  | [], f => f
  | (m, v) :: vs, f => fun x =>
    ∫ t : ℝ, Real.exp (m * t) * tiltedList vs f (x + t • v) ∂gaussianReal 0 1

/-- Sum of the normalizing log moments. -/
noncomputable def priceCost (vs : List (ℝ × E)) :=
  (vs.map fun p => p.1 ^ 2 / 2).sum

theorem tiltedList_eq (vs : List (ℝ × E)) (f : E → ℝ) (x : E) :
    tiltedList vs f x = Real.exp (priceCost vs) * gaussList vs f x := by
  induction vs generalizing x with
  | nil => simp [tiltedList, gaussList, priceCost]
  | cons p vs ih =>
    rcases p with ⟨m, v⟩
    have he : priceCost ((m, v) :: vs) = m ^ 2 / 2 + priceCost vs := by simp [priceCost]
    rw [tiltedList, gaussList, he, Real.exp_add, step_integral]
    dsimp only
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [smul_eq_mul, ih, slice, ← mul_assoc, scalar_tilt]
    ring

noncomputable def tiltedMesh (G : Set E) (vs : List (ℝ × E)) :=
  tiltedList vs (G.indicator fun _ => (1 : ℝ))

theorem tiltedMesh_eq (G : Set E) (vs : List (ℝ × E)) (x : E) :
    tiltedMesh G vs x = Real.exp (priceCost vs) * meshMass G vs x :=
  tiltedList_eq _ _ _

section Starts

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {D : Set Y} {G : Set E}

/-- Log concavity for a Gaussian event with an arbitrary finite linear terminal price.
Nothing assumes the mark is independent of the constraint or the covariance is invertible. -/
theorem tilted_mesh_log_concave (hne : G.Nonempty) (hG : Convex ℝ G) (hc : IsClosed G)
    (vs : List (ℝ × E)) (L : Y →ₗ[ℝ] E) (d : E) (hD : Convex ℝ D)
    (hpos : ∀ y ∈ D, 0 < tiltedMesh G vs (L y + d)) :
    ConcaveOn ℝ D fun y => Real.log (tiltedMesh G vs (L y + d)) := by
  have hp (y : Y) (hy : y ∈ D) : 0 < meshMass G vs (L y + d) := by
    have he := hpos y hy
    rw [tiltedMesh_eq] at he
    exact pos_of_mul_pos_right he (Real.exp_pos _).le
  have hbase := gaussian_mesh_log_concave hne hG hc vs L d hD hp
  have he (y : Y) (hy : y ∈ D) :
      Real.log (tiltedMesh G vs (L y + d)) =
        priceCost vs + Real.log (meshMass G vs (L y + d)) := by
    rw [tiltedMesh_eq, Real.log_mul (Real.exp_pos _).ne' (hp y hy).ne', Real.log_exp]
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmix := hbase.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hmix ⊢
  rw [he x hx, he y hy, he _ (hD hx hy ha hb hab)]
  linarith [congrArg (fun t => t * priceCost vs) hab]

end Starts

end RenewableSelfRevision.LogConcave


