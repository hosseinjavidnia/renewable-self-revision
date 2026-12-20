import RenewableSelfRevision.Spill.Coordinates
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
open scoped InnerProductSpace
open Multiplier
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)

/-- Orthogonal residual of a mark in the driving noise coordinates. -/
def residual : V →ₗ[ℝ] EuclideanSpace ℝ ι :=
  prices L P - (LinearMap.range (load X L)).starProjection.toLinearMap.comp (prices L P)

omit [FiniteDimensional ℝ V] in
theorem residue (z : V) :
    ‖residual X L P z‖^2 = ‖prices L P z‖^2 - ‖fit (load X L) (prices L P z)‖^2 := by
  change ‖prices L P z - fit (load X L) (prices L P z)‖^2 = _
  rw [norm_sub_sq_real,fit_inner,explained]
  ring

theorem same_shift (g : E →L[ℝ] ℝ) {y : EuclideanSpace ℝ κ}
    (hy : load X L y = fit (load X L) (coefficients L g)) :
    X (Wiener.drift L g) = X (Wiener.drift L (mix X y)) := by
  funext j
  rw [←load_coord,←load_coord]
  change _ = ⟪load X L (EuclideanSpace.single j 1),load X L y⟫_ℝ
  rw [hy,real_inner_comm,fit_cross,real_inner_comm]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hd : Joint.Geometry G γ) (ht : 0 < T)

def inverse (hd : Joint.Geometry G γ) :=
  Trace.solve (load X L) ⟨spill X G L hd,supported X G L hd⟩

def projected (hd : Joint.Geometry G γ) :=
  (prices L P).adjoint (load X L (inverse X G L hd))

include hd in
theorem recover : gram (load X L) (inverse X G L hd) = spill X G L hd :=
  Trace.solve_gram (load X L) ⟨spill X G L hd,supported X G L hd⟩

include hd in
theorem projection (g : E →L[ℝ] ℝ) :
    mean X G L hd g = -⟪load X L (inverse X G L hd),coefficients L g⟫_ℝ := by
  obtain ⟨y,hy⟩ := fit_mem (load X L) (coefficients L g)
  have he := regress X G L hd g (mix X y) (same_shift X L g hy)
  rw [he.1,real_inner_comm,fit_cross,← hy,real_inner_comm,←gram_eval,recover,spill_inner,neg_neg]

include hd in
theorem priced (z : V) :
    mean X G L hd (priceMap P z) = -⟪projected X G L P hd,z⟫_ℝ := by
  rw [projection,projected,LinearMap.adjoint_inner_left]
  rfl

include hd in
theorem price_bounds (z : V) :
    Upper.fullPressure X G L (priceMap P z) - Upper.fullPressure X G L 0 +
      ⟪projected X G L P hd,z⟫_ℝ ∈ Icc (‖residual X L P z‖^2/2) (‖prices L P z‖^2/2) := by
  obtain ⟨y,hy⟩ := fit_mem (load X L) (coefficients L (priceMap P z))
  have he := regress X G L hd _ _ (same_shift X L _ hy)
  have hz : bias X G L (priceMap P z) = -⟪projected X G L P hd,z⟫_ℝ := priced X G L P hd z
  have hc : bias X G L (mix X y) = -⟪projected X G L P hd,z⟫_ℝ := he.1.symm.trans hz
  have hq : quadratic L (priceMap P z) = ‖prices L P z‖^2/2 := by rw [quadratic,prices_norm]
  have hw : quadratic L (mix X y) = ‖fit (load X L) (prices L P z)‖^2/2 := by
    change _ = ‖fit (load X L) (coefficients L (priceMap P z))‖^2/2
    rw [←hy,load,LinearMap.comp_apply,coefficients_norm]
    rfl
  rw [residue]
  constructor
  · linarith [he.2,(envelope X G L hd (mix X y)).1]
  linarith [(envelope X G L hd (priceMap P z)).2]

end RenewableSelfRevision.Spill
