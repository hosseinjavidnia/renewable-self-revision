import RenewableSelfRevision.LogConcave.Tilt
import Mathlib.MeasureTheory.Integral.Pi

/-!
# From a finite independent normal vector to the iterated Gaussian integral

The linear price and all sampled resource coordinates can use the same drivers.
The number of drivers can exceed, equal or be less than the number of coordinates.
-/

namespace RenewableSelfRevision.LogConcave
open Set MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Set E}

noncomputable def standardDrivers (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (standardDrivers n) := by
  unfold standardDrivers
  infer_instance

noncomputable def driverWeight {n : ℕ} (G : Set E) (x : E)
    (m : Fin n → ℝ) (v : Fin n → E) (t : Fin n → ℝ) : ℝ :=
  Real.exp (∑ i, m i * t i) *
    G.indicator (fun _ => (1 : ℝ)) (x + ∑ i, t i • v i)

theorem driverWeight_integrable {n : ℕ} (hG : IsClosed G) (x : E)
    (m : Fin n → ℝ) (v : Fin n → E) :
    Integrable (driverWeight G x m v) (standardDrivers n) := by
  let A := (fun t : Fin n → ℝ => x + ∑ i, t i • v i) ⁻¹' G
  have ha : MeasurableSet A := (hG.preimage (by fun_prop :
    Continuous (fun t : Fin n → ℝ => x + ∑ i, t i • v i))).measurableSet
  have he : driverWeight G x m v = A.indicator (fun t => ∏ i, Real.exp (m i * t i)) := by
    ext t
    by_cases h : x + ∑ i, t i • v i ∈ G <;> simp [driverWeight, A, h, Real.exp_sum]
  rw [he]
  exact (Integrable.fintype_prod (f := fun i t => Real.exp (m i * t))
    (μ := fun _ => gaussianReal 0 1) (fun i => integrable_exp_mul_gaussianReal _)).indicator ha

theorem driverWeight_cons {n : ℕ} (G : Set E) (x : E)
    (m : Fin (n+1) → ℝ) (v : Fin (n+1) → E) (a : ℝ) (t : Fin n → ℝ) :
    driverWeight G x m v (Fin.cons a t) =
      Real.exp (m 0 * a) * driverWeight G (x + a • v 0)
        (fun i => m i.succ) (fun i => v i.succ) t := by
  unfold driverWeight
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => (Fin.cons a t : Fin (n+1) → ℝ) i • v i)]
  simp [Real.exp_add, mul_assoc, add_assoc]

/-- Fubini identifies the explicit product-normal integral with the successive
one-dimensional integrations used in the log-concavity proof. -/
theorem driver_integral_eq {n : ℕ} (hG : IsClosed G) (x : E)
    (m : Fin n → ℝ) (v : Fin n → E) :
    (∫ t, driverWeight G x m v t ∂standardDrivers n) =
      tiltedMesh G (List.ofFn fun i => (m i, v i)) x := by
  induction n generalizing x with
  | zero =>
    simp [driverWeight, tiltedMesh, tiltedList]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have he : MeasurePreserving e ((gaussianReal 0 1).prod (standardDrivers n))
        (standardDrivers (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0).symm
    have hint := (he.integrable_comp_emb e.measurableEmbedding).mpr
      (driverWeight_integrable hG x m v)
    rw [← he.integral_comp', integral_prod (fun p => driverWeight G x m v (e p)) hint, tiltedMesh, List.ofFn_succ, tiltedList]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    have he' (t : Fin n → ℝ) : e (a, t) = Fin.cons a t := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    simp_rw [he', driverWeight_cons, integral_const_mul, ih]
    rfl




section Law

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Joint pushforward of the vector of mesh tests and the terminal price from
independent standard normals. In particular every coordinate may share drivers. -/
noncomputable def driverLaw {n : ℕ} (m : Fin n → ℝ) (v : Fin n → E) : Measure (E × ℝ) :=
  (standardDrivers n).map (fun t => (∑ i, t i • v i, ∑ i, m i * t i))

theorem event_mass_of_driver_law {n : ℕ} (hG : IsClosed G) (x : E)
    (m : Fin n → ℝ) (v : Fin n → E) (R : Ω → E) (Z : Ω → ℝ)
    (hR : Measurable R) (hZ : Measurable Z)
    (hlaw : μ.map (fun ω => (R ω, Z ω)) = driverLaw m v) :
    (∫ ω, {u | x + R u ∈ G}.indicator (fun u => Real.exp (Z u)) ω ∂μ) =
      tiltedMesh G (List.ofFn fun i => (m i, v i)) x := by
  let k (p : E × ℝ) := Real.exp p.2 * G.indicator (fun _ => (1 : ℝ)) (x + p.1)
  have hk : Measurable k := measurable_snd.exp.mul
    ((measurable_const.indicator hG.measurableSet).comp (measurable_const.add measurable_fst))
  let d (t : Fin n → ℝ) := (∑ i, t i • v i, ∑ i, m i * t i)
  have hd : Measurable d := (show Continuous d by unfold d; fun_prop).measurable
  calc
    _ = ∫ ω, k (R ω, Z ω) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases h : x + R ω ∈ G <;> simp [k, h]
    _ = ∫ p, k p ∂(μ.map (fun ω => (R ω, Z ω))) :=
      (integral_map (hR.prodMk hZ).aemeasurable hk.aestronglyMeasurable).symm
    _ = ∫ t, k (d t) ∂standardDrivers n := by
      rw [hlaw]
      exact integral_map hd.aemeasurable hk.aestronglyMeasurable
    _ = _ := driver_integral_eq hG x m v

end Law

end RenewableSelfRevision.LogConcave
