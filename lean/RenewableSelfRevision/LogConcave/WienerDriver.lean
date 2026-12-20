import RenewableSelfRevision.LogConcave.Path
import RenewableSelfRevision.Wiener.Refinement

/-!
# Finite Gaussian driver laws for the constructed Wiener process

Partition increments are obtained from a standard normal array by multiplying each
row by the square root of its time length and applying the given linear covariance map.
Zero-length intervals and singular maps are included.
-/

namespace RenewableSelfRevision.LogConcave
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Wiener
open scoped NNReal

theorem standard_array {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (e : κ × ι ≃ Fin d) :
    MeasurePreserving (fun (t : Fin d → ℝ) (k : κ) (i : ι) => t (e (k, i)))
      (standardDrivers d)
      (Measure.pi (fun _ : κ => Measure.pi (fun _ : ι => gaussianReal 0 1))) := by
  let P := Measure.pi (fun _ : κ => Measure.pi (fun _ : ι => gaussianReal 0 1))
  let pack (x : κ → ι → ℝ) (j : Fin d) := x (e.symm j).1 (e.symm j).2
  let split (x : Fin d → ℝ) (k : κ) (i : ι) := x (e (k, i))
  have mp : Measurable pack := by unfold pack; fun_prop
  have ms : Measurable split := by unfold split; fun_prop
  have hp : standardDrivers d = P.map pack := by
    refine Measure.pi_eq fun s hs => ?_
    have he : pack ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun k => Set.univ.pi fun i => s (e (k, i)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro h k i
        simpa [pack] using h (e (k, i))
      · intro h j
        simpa [pack] using h (e.symm j).1 (e.symm j).2
    rw [Measure.map_apply mp (.univ_pi hs), he, ← e.prod_comp, Fintype.prod_prod_type]
    simp [P, Measure.pi_pi]
  refine ⟨ms, ?_⟩
  change (standardDrivers d).map split = P
  rw [hp, Measure.map_map ms mp]
  have hid : split ∘ pack = id := by ext x k i; simp [split, pack]
  rw [hid, Measure.map_id]

theorem standard_scale (δ : ℝ≥0) :
    MeasurePreserving (fun t : ℝ => Real.sqrt δ * t)
      (gaussianReal 0 1) (gaussianReal 0 δ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt δ.coe_nonneg)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (L : (ι → ℝ) →L[ℝ] E)

theorem partition_standard {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    ∃ d : ℕ, ∃ R : (Fin d → ℝ) →L[ℝ] (Fin n → E),
      (law L).map (deltas t n) = (standardDrivers d).map R := by
  let d := Fintype.card (Fin n × ι)
  let e : Fin n × ι ≃ Fin d := Fintype.equivFin _
  let R : (Fin d → ℝ) →L[ℝ] (Fin n → E) := ContinuousLinearMap.pi fun k =>
    L.comp (ContinuousLinearMap.pi fun i =>
      (Real.sqrt (dt t k.val) : ℝ) • ContinuousLinearMap.proj (e (k, i)))
  have hscale := measurePreserving_pi (fun _ : Fin n => Measure.pi (fun _ : ι =>
      gaussianReal 0 1))
    (fun k => Measure.pi (fun _ : ι => gaussianReal 0 (dt t k.val)))
    (f := fun k (x : ι → ℝ) i => Real.sqrt (dt t k.val) * x i)
    (fun k => measurePreserving_pi _ _ (f := fun _ x => Real.sqrt (dt t k.val) * x)
      (fun _ => standard_scale _))
  have hL := measurePreserving_pi
    (fun k : Fin n => Measure.pi (fun _ : ι => gaussianReal 0 (dt t k.val)))
    (fun k => stepLaw L (dt t k.val)) (f := fun _ => L)
    (fun _ => ⟨L.continuous.measurable, rfl⟩)
  refine ⟨d, R, ?_⟩
  rw [(joint_law L ht n).map_eq]
  exact (hL.comp (hscale.comp (standard_array e))).map_eq.symm


/-- Any finite family of observation times is covered by one monotone partition.
Reconstruction by prefix sums is linear in its increments. -/
theorem samples_standard {J : Type*} [Fintype J] (t : J → ℝ≥0) :
    ∃ d : ℕ, ∃ R : (Fin d → ℝ) →L[ℝ] (J → E),
      (law L).map (fun w j => w (t j) - w 0) = (standardDrivers d).map R := by
  let S := Finset.univ.image t
  have hc (j : J) : ∃ k, k ≤ S.card ∧ grid S k = t j :=
    grid_covers S ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩
  choose k hle he using hc
  let F : (Fin S.card → E) →L[ℝ] J → E := ContinuousLinearMap.pi fun j =>
    ∑ i : Fin (k j), ContinuousLinearMap.proj (Fin.castLE (hle j) i)
  have heval : (fun (w : C(ℝ≥0, E)) j => w (t j) - w 0) =
      F ∘ deltas (grid S) S.card := by
    ext w j
    simp only [Function.comp_apply, F, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.proj_apply]
    change w (t j) - w 0 =
      ∑ i : Fin (k j), (w (grid S (i.val + 1)) - w (grid S i.val))
    rw [Fin.sum_univ_eq_sum_range (fun i => w (grid S (i + 1)) - w (grid S i)),
      Finset.sum_range_sub (fun i => w (grid S i)), he j]
    simp [grid]
  obtain ⟨d, R, hR⟩ := partition_standard L (grid_mono S) S.card
  refine ⟨d, F.comp R, ?_⟩
  rw [heval, ← Measure.map_map F.continuous.measurable (deltas_measurable _ _), hR,
    Measure.map_map F.continuous.measurable R.continuous.measurable]
  rfl

section Outputs

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]

/-- Express a linear pushforward by its coordinate columns, with the last output a scalar
price sharing the same independent coordinates as the resource observations. -/
theorem to_driver_law {d : ℕ} (R : (Fin d → ℝ) →L[ℝ] B × ℝ) :
    ∃ (m : Fin d → ℝ) (v : Fin d → B), (standardDrivers d).map R = driverLaw m v := by
  let e (i : Fin d) : Fin d → ℝ := Pi.single i 1
  refine ⟨fun i => (R (e i)).2, fun i => (R (e i)).1, ?_⟩
  unfold driverLaw
  congr 1
  ext t
  all_goals
    have hexp : (∑ i, t i • e i) = t := by
      convert Finset.univ_sum_single t using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ext j
      simp [e, Pi.single_apply, mul_ite]
    have hsum : R t = ∑ i, t i • R (e i) := by
      conv_lhs => rw [← hexp, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul R _ _
    rw [hsum]
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, smul_eq_mul, mul_comm]

variable [BorelSpace B]

theorem priced_samples_law {J : Type*} [Fintype J] (t : J → ℝ≥0)
    (R : (J → E) →L[ℝ] B × ℝ) :
    ∃ d : ℕ, ∃ (m : Fin d → ℝ) (v : Fin d → B),
      (law L).map (fun w => R (fun j => w (t j) - w 0)) = driverLaw m v := by
  obtain ⟨d, P, hP⟩ := samples_standard L t
  obtain ⟨m, v, hR⟩ := to_driver_law (R.comp P)
  have hs : Measurable (fun (w : C(ℝ≥0, E)) j => w (t j) - w 0) :=
    measurable_pi_iff.mpr fun _ => (eval_measurable _).sub (eval_measurable _)
  refine ⟨d, m, v, ?_⟩
  change (law L).map (R ∘ (fun (w : C(ℝ≥0, E)) j => w (t j) - w 0)) = _
  rw [← Measure.map_map R.continuous.measurable hs, hP,
    Measure.map_map R.continuous.measurable P.continuous.measurable]
  exact hR

end Outputs

end RenewableSelfRevision.LogConcave


