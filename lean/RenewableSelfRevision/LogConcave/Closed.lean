import RenewableSelfRevision.LogConcave.Gaussian
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuous

/-!
# Gaussian mass of a translated closed convex set

Continuous log-concave penalties approximate its indicator from above. Dominated
convergence is applied separately at every scalar Gaussian integration.
-/

namespace RenewableSelfRevision.LogConcave
open Set Filter Topology MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Set E}

/-- The distance to a nonempty convex set is a convex function. -/
theorem distance_convex (hne : G.Nonempty) (hG : Convex ℝ G) :
    ConvexOn ℝ univ (fun x => Metric.infDist x G) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu, hxu⟩ := (Metric.infDist_lt_iff hne).mp
    (lt_add_of_pos_right (Metric.infDist x G) hε)
  obtain ⟨v, hv, hyv⟩ := (Metric.infDist_lt_iff hne).mp
    (lt_add_of_pos_right (Metric.infDist y G) hε)
  refine (Metric.infDist_le_dist_of_mem (hG hu hv ha hb hab)).trans ?_
  have he : a • x + b • y - (a • u + b • v) = a • (x - u) + b • (y - v) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm]
  rw [dist_eq_norm, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [dist_eq_norm] at hxu hyv
  linarith [mul_le_mul_of_nonneg_left hxu.le ha, mul_le_mul_of_nonneg_left hyv.le hb,
    congrArg (fun t => t * ε) hab]

noncomputable def penalty (G : Set E) (n : ℕ) (x : E) : ℝ :=
  Real.exp (-(n * Metric.infDist x G))

theorem penalty_regular (hne : G.Nonempty) (hG : Convex ℝ G) (n : ℕ) :
    Regular (penalty G n) := by
  refine ⟨Real.continuous_exp.comp (continuous_const.mul (Metric.continuous_infDist_pt G)).neg,
    fun _ => Real.exp_pos _, fun _ => Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)),
    convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hc := (distance_convex hne hG).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [penalty, Real.log_exp, smul_eq_mul] at hc ⊢
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

omit [NormedSpace ℝ E] in
theorem penalty_antitone (G : Set E) : Antitone (penalty G) := by
  intro n m hnm x
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hnm) Metric.infDist_nonneg))

omit [NormedSpace ℝ E] in
theorem penalty_limit (hne : G.Nonempty) (hc : IsClosed G) (x : E) :
    Tendsto (fun n => penalty G n x) atTop (𝓝 (G.indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ G
  · simp [hx, penalty, Metric.infDist_zero_of_mem]
  · rw [Set.indicator_of_notMem hx]
    have hp := (hc.notMem_iff_infDist_pos hne).mp hx
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp))

theorem list_limit (vs : List (ℝ × E)) {f : ℕ → E → ℝ} {g : E → ℝ}
    (hreg : ∀ n, Regular (f n)) (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (x : E) :
    Tendsto (fun n => gaussList vs (f n) x) atTop (𝓝 (gaussList vs g x)) := by
  induction vs generalizing x with
  | nil => exact ht x
  | cons p vs ih =>
    rcases p with ⟨m, v⟩
    simp only [gaussList, gaussStep]
    refine tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun n => ?_) ⟨1, Eventually.of_forall fun n => ?_⟩ ?_
    · exact (((hreg n).list vs).cont.comp
        (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable
    · refine ae_of_all _ fun t => ?_
      rw [Real.norm_of_nonneg (((hreg n).list vs).pos _).le]
      exact ((hreg n).list vs).bound _
    · exact ae_of_all _ fun t => ih (x + t • v)

theorem list_mono (vs : List (ℝ × E)) {f g : E → ℝ} (hf : Regular f)
    (hg : Regular g) (hle : f ≤ g) : gaussList vs f ≤ gaussList vs g := by
  induction vs with
  | nil => exact hle
  | cons p vs ih =>
    rcases p with ⟨m, v⟩
    intro x
    simp only [gaussList, step_integral]
    exact integral_mono ((hf.list vs).slice_integrable m v x)
      ((hg.list vs).slice_integrable m v x)
      (fun t => mul_le_mul_of_nonneg_left (ih _) (gaussianPDFReal_nonneg _ _ _))


/-- The probability of a translated closed convex mesh event, with one direction
for each independent scalar Gaussian driver. Directions may be repeated or zero. -/
noncomputable def meshMass (G : Set E) (vs : List (ℝ × E)) :=
  gaussList vs (G.indicator fun _ => (1 : ℝ))

theorem mesh_limit (hne : G.Nonempty) (hG : Convex ℝ G) (hc : IsClosed G)
    (vs : List (ℝ × E)) (x : E) :
    Tendsto (fun n => gaussList vs (penalty G n) x) atTop (𝓝 (meshMass G vs x)) :=
  list_limit vs (penalty_regular hne hG) (penalty_limit hne hc) x

theorem mesh_upperSemicontinuous (hne : G.Nonempty) (hG : Convex ℝ G) (hc : IsClosed G)
    (vs : List (ℝ × E)) : UpperSemicontinuous (meshMass G vs) := by
  let f (n : ℕ) := gaussList vs (penalty G n)
  have hf (n : ℕ) := (penalty_regular hne hG n).list vs
  have hm : Antitone f := fun _ _ h => list_mono vs (penalty_regular hne hG _)
    (penalty_regular hne hG _) (penalty_antitone G h)
  have hu (x : E) (n : ℕ) : meshMass G vs x ≤ f n x :=
    le_of_tendsto (mesh_limit hne hG hc vs x)
      ((eventually_ge_atTop n).mono fun _ h => hm h x)
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro a
  have he : meshMass G vs ⁻¹' Iio a = ⋃ n, (f n) ⁻¹' Iio a := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ((mesh_limit hne hG hc vs x).eventually_lt_const hx).exists
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (hu x n).trans_lt hn
  rw [he]
  exact isOpen_iUnion fun n => isOpen_Iio.preimage (hf n).cont

section Pullback

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {D : Set Y}

/-- Passage to a pointwise positive limit for the logarithms. Positivity is needed
only on the chosen start region, even if the limiting integral vanishes elsewhere. -/
theorem log_concave_limit (hD : Convex ℝ D) {f : ℕ → Y → ℝ} {g : Y → ℝ}
    (hcon : ∀ n, ConcaveOn ℝ D (fun y => Real.log (f n y)))
    (hpos : ∀ y ∈ D, 0 < g y)
    (ht : ∀ y ∈ D, Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    ConcaveOn ℝ D fun y => Real.log (g y) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := hD hx hy ha hb hab
  refine le_of_tendsto_of_tendsto
    ((((ht x hx).log (hpos x hx).ne').const_mul a).add
      (((ht y hy).log (hpos y hy).ne').const_mul b))
    ((ht _ hxy).log (hpos _ hxy).ne') (Eventually.of_forall fun n => ?_)
  exact (hcon n).2 hx hy ha hb hab

/-- Finite-dimensional Gaussian Prékopa theorem for the translated closed convex
constraint, pulled back along any affine map of initial conditions. -/
theorem gaussian_mesh_log_concave (hne : G.Nonempty) (hG : Convex ℝ G) (hc : IsClosed G)
    (vs : List (ℝ × E)) (L : Y →ₗ[ℝ] E) (d : E) (hD : Convex ℝ D)
    (hpos : ∀ y ∈ D, 0 < meshMass G vs (L y + d)) :
    ConcaveOn ℝ D fun y => Real.log (meshMass G vs (L y + d)) := by
  refine log_concave_limit hD (f := fun n y => gaussList vs (penalty G n) (L y + d))
    (fun n => ?_) hpos (fun y _ => mesh_limit hne hG hc vs _)
  have hreg := (penalty_regular hne hG n).list vs
  refine ⟨hD, ?_⟩
  intro x _ y _ a b ha hb hab
  have he : L (a • x + b • y) + d = a • (L x + d) + b • (L y + d) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm,
      ← add_smul, hab, one_smul]
  dsimp only
  rw [he]
  exact hreg.concave.2 (mem_univ _) (mem_univ _) ha hb hab

end Pullback

end RenewableSelfRevision.LogConcave
