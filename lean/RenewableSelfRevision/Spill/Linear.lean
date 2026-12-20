import RenewableSelfRevision.Spill.Limit
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hd : Joint.Geometry G γ) (ht : 0 < T)

/-- The equilibrium response of terminal observations on surviving paths. -/
def mean (hd : Joint.Geometry G γ) : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun := bias X G L
  map_add' g h := by
    refine tendsto_nhds_unique (average X G L hd _) ?_
    apply ((average X G L hd g).add (average X G L hd h)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [finiteMean, ht,add_price]
  map_smul' u g := by
    refine tendsto_nhds_unique (average X G L hd _) ?_
    apply ((average X G L hd g).const_mul u).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [finiteMean,ht,rescale]

include hd in
theorem line (g : E →L[ℝ] ℝ) (u : ℝ) :
    Upper.fullPressure X G L (u • g) - Upper.fullPressure X G L 0 ∈
      Icc (u * mean X G L hd g) (u * mean X G L hd g + u^2 * quadratic L g) := by
  have hh : bias X G L (u • g) = u * mean X G L hd g :=
    (mean X G L hd).map_smul u g
  rw [←hh,←scale]
  exact envelope X G L hd _

include hd in
theorem orthogonal (g : E →L[ℝ] ℝ) (h : X (Wiener.drift L g) = 0) :
    Upper.fullPressure X G L g = Upper.fullPressure X G L 0 + quadratic L g ∧
    mean X G L hd g = 0 := by
  have eq (a : E →L[ℝ] ℝ) (ha : X (Wiener.drift L a) = 0) :
      Upper.fullPressure X G L a = Upper.fullPressure X G L 0 + quadratic L a := by
    have hc := hd.compact.isClosed
    have ht := Upper.drift_loss_limit X G L a hd.down hd.nn hc hd.pos hd.box
    have hu := Upper.drift_loss_limit X G L 0 hd.down hd.nn hc hd.pos hd.box
    have h₀ : X (Wiener.drift L 0) = 0 := by change X (linearDrift L 0) = 0; simp
    rw [ha] at ht
    rw [h₀] at hu
    have he := tendsto_nhds_unique ht hu
    change quadratic L a - _ = quadratic L 0 - _ at he
    rw [origin] at he
    linarith
  have hn : X (Wiener.drift L (-g)) = 0 := by
    change X (linearDrift L (-g)) = 0
    rw [map_neg,map_neg]
    change X (linearDrift L g) = 0 at h
    rw [h,neg_zero]
  have hi (a : E →L[ℝ] ℝ) (h : X (Wiener.drift L a) = 0) :
      0 ≤ mean X G L hd a := by
    change 0 ≤ bias X G L a
    linarith [(envelope X G L hd a).2,eq a h]
  refine ⟨eq g h,le_antisymm ?_ (hi g h)⟩
  simpa using hi (-g) hn

include hd in
theorem regress (g f : E →L[ℝ] ℝ) (h : X (Wiener.drift L g) = X (Wiener.drift L f)) :
    mean X G L hd g = mean X G L hd f ∧
    Upper.fullPressure X G L g - quadratic L g =
      Upper.fullPressure X G L f - quadratic L f := by
  have hm := orthogonal X G L hd (g-f) (by
    change X (linearDrift L (g-f)) = 0
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr h)
  have he := hm.2
  rw [map_sub] at he
  refine ⟨sub_eq_zero.mp he,?_⟩
  have hc := hd.compact.isClosed
  have ht := Upper.drift_loss_limit X G L g hd.down hd.nn hc hd.pos hd.box
  have hu := Upper.drift_loss_limit X G L f hd.down hd.nn hc hd.pos hd.box
  rw [h] at ht
  unfold quadratic
  linarith [tendsto_nhds_unique ht hu]

end RenewableSelfRevision.Spill
