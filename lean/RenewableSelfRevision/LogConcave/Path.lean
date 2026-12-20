import RenewableSelfRevision.LogConcave.Geometry
import RenewableSelfRevision.LogConcave.Product
import RenewableSelfRevision.LogConcave.Limit

/-!
# Log concavity for the reflected Gaussian path test

This file assembles the geometric, measure-theoretic and one-dimensional transport
arguments. The finite-law hypothesis is a pushforward from independent standard normal
coordinates to observed increments and the terminal price. No Gaussian log-concavity
theorem or regularity of a density on the output space is assumed.
-/

namespace RenewableSelfRevision.LogConcave
open Set MeasureTheory RenewableSelfRevision.Coefficient

variable {I F : Type*} {T : ℝ} {Ω : Type*} [MeasurableSpace Ω]

abbrev Stack (I F : Type*) (n : ℕ) := Fin (n + 1) → I ⊕ F → ℝ

def startLin (I F : Type*) (n : ℕ) : (I → ℝ) →ₗ[ℝ] Stack I F n where
  toFun y _ := Sum.elim y (fun _ => 0)
  map_add' x y := by ext k i; cases i <;> simp
  map_smul' c x := by ext k i; cases i <;> simp

def tests (I F : Type*) (n : ℕ) (k : Fin (n + 1)) :
    Stack I F n →ₗ[ℝ] (I ⊕ F → ℝ) := LinearMap.proj k

def stack (u : ℕ → timeSet F T) (w : Ω → ℝ → I ⊕ F → ℝ) (n : ℕ) (ω : Ω) :
    Stack I F n := fun k => testVector 0 (w ω) (u k.val).val

theorem stack_measurable (u : ℕ → timeSet F T) (w : Ω → ℝ → I ⊕ F → ℝ)
    (hw : ∀ t i, Measurable fun ω => w ω t i) (n : ℕ) :
    Measurable (stack u w n) := by
  refine measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr ?_
  rintro (i | j)
  · exact measurable_const.add (hw _ _)
  · exact (hw _ _).sub (hw _ _)

variable [Fintype I] [Fintype F]

def finiteEvent (u : ℕ → timeSet F T) (w : Ω → ℝ → I ⊕ F → ℝ)
    (G : Set (I ⊕ F → ℝ)) (n : ℕ) (y : I → ℝ) : Set Ω :=
  {ω | startLin I F n y + stack u w n ω ∈ meshConstraint G (tests I F n)}

omit [MeasurableSpace Ω] in
theorem finiteEvent_iff (u : ℕ → timeSet F T) (w : Ω → ℝ → I ⊕ F → ℝ)
    (G : Set (I ⊕ F → ℝ)) (n : ℕ) (y : I → ℝ) (ω : Ω) :
    ω ∈ finiteEvent u w G n y ↔
    ∀ k ≤ n, mixedClip (testVector y (w ω) (u k).val) ∈ G := by
  have he (k : Fin (n + 1)) :
      tests I F n k (startLin I F n y + stack u w n ω) = testVector y (w ω) (u k.val).val := by
    ext i
    change startLin I F n y k i + testVector 0 (w ω) (u k.val).val i = _
    cases i <;> simp [startLin, testVector]
  simp only [finiteEvent, mem_setOf_eq, meshConstraint, mem_iInter, mem_preimage, he]
  exact ⟨fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩,
    fun h k => h k.val (Nat.le_of_lt_succ k.isLt)⟩

def continuousEvent (w : Ω → ℝ → I ⊕ F → ℝ) (G : Set (I ⊕ F → ℝ))
    (T : ℝ) (y : I → ℝ) : Set Ω := {ω | ∀ t ∈ Icc 0 T, mixedPath y (w ω) t ∈ G}

omit [MeasurableSpace Ω] in
theorem continuousEvent_eq (u : ℕ → timeSet F T) (hu : DenseRange u)
    {w : Ω → ℝ → I ⊕ F → ℝ} (hw : ∀ ω, Continuous (w ω)) (hw₀ : ∀ ω, w ω 0 = 0)
    {G : Set (I ⊕ F → ℝ)} (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g) (hc : IsClosed G)
    (y : I → ℝ) :
    continuousEvent w G T y = ⋂ n, finiteEvent u w G n y := by
  ext ω
  simp only [continuousEvent, mem_setOf_eq, mem_iInter, finiteEvent_iff]
  exact mixedPath_iff_dense_tests (hw ω) (hw₀ ω) hd hn hc y u hu



theorem finiteEvent_measurable (u : ℕ → timeSet F T)
    {w : Ω → ℝ → I ⊕ F → ℝ} (hw : ∀ t i, Measurable fun ω => w ω t i)
    {G : Set (I ⊕ F → ℝ)} (hc : IsClosed G) (n : ℕ) (y : I → ℝ) :
    MeasurableSet (finiteEvent u w G n y) := by
  have he := meshConstraint_closed hc (tests I F n) (fun k => continuous_apply k)
  exact he.measurableSet.preimage
    ((measurable_const (a := startLin I F n y)).add (stack_measurable u w hw n))

/-- The weighted mass of the actual mixed reflected event has a concave logarithm on
every convex set of positive-mass starts. The joint scalar-normal representation is
only required on finite tuples of observations, and may vary in dimension. -/
theorem reflected_mass_log_concave
    (μ : Measure Ω) (w : Ω → ℝ → I ⊕ F → ℝ) (Z : Ω → ℝ)
    (hw : ∀ ω, Continuous (w ω)) (hw₀ : ∀ ω, w ω 0 = 0)
    (hwm : ∀ t i, Measurable fun ω => w ω t i) (hZ : Measurable Z)
    (hi : Integrable (fun ω => Real.exp (Z ω)) μ)
    (u : ℕ → timeSet F T) (hu : DenseRange u)
    (hlaw : ∀ n, ∃ d : ℕ, ∃ (m : Fin d → ℝ) (v : Fin d → Stack I F n),
      μ.map (fun ω => (stack u w n ω, Z ω)) = driverLaw m v)
    {G : Set (I ⊕ F → ℝ)} (hG : Convex ℝ G) (hc : IsClosed G) (hd : Downward G)
    (hn : ∀ g ∈ G, 0 ≤ g) (hzero : 0 ∈ G)
    {D : Set (I → ℝ)} (hD : Convex ℝ D)
    (hp : ∀ y ∈ D, 0 < ∫ ω, (continuousEvent w G T y).indicator
      (fun a => Real.exp (Z a)) ω ∂μ) :
    ConcaveOn ℝ D fun y => Real.log (∫ ω, (continuousEvent w G T y).indicator
      (fun a => Real.exp (Z a)) ω ∂μ) := by
  choose d m v hv using hlaw
  simp_rw [continuousEvent_eq u hu hw hw₀ hd hn hc] at hp ⊢
  let G' (n : ℕ) := meshConstraint G (tests I F n)
  have hc' (n : ℕ) : IsClosed (G' n) :=
    meshConstraint_closed hc _ (fun k => continuous_apply k)
  refine decreasing_gaussian_log_concave hi (fun a => (Real.exp_pos (Z a)).le)
    hD (finiteEvent u w G) ?_ (fun n y _ => finiteEvent_measurable u hwm hc n y)
    G' (fun n => meshConstraint_nonempty hzero _)
    (fun n => meshConstraint_convex hG hd hn _) hc'
    (fun n => List.ofFn fun i => (m n i, v n i)) (startLin I F) (fun _ => 0)
    (fun n y _ => ?_) hp
  · intro y _ i j hij ω hω
    exact (finiteEvent_iff _ _ _ _ _ _).mpr fun k hk =>
      (finiteEvent_iff _ _ _ _ _ _).mp hω k (hk.trans hij)
  · rw [add_zero]
    exact event_mass_of_driver_law (hc' n) _ (m n) (v n) _ _ (stack_measurable u w hwm n)
      hZ (hv n)

end RenewableSelfRevision.LogConcave
