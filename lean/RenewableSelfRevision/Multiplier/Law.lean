import RenewableSelfRevision.Multiplier.Driver
import RenewableSelfRevision.Joint.Formula

/-!
# Single-store cost and scalar one-sided prices

All variables here are those of the finite normalized edge model. Resource
variance and explained fraction are evaluated on its corrected driver.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Markov Markov.Law Coefficient Lower Joint Upper Service Wiener
open scoped Classical InnerProductSpace

variable {S A E V : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : Unit → E →L[ℝ] ℝ) (P : E →L[ℝ] V)

abbrev lawVariance := RobinPass.variance (ContinuousLinearMap.pi ℓ) (lawMap Q o Y)

abbrev lawFraction := explainedFraction (ContinuousLinearMap.pi ℓ) (lawMap Q o Y) P

omit [MeasurableSpace E] [BorelSpace E] in
theorem variance_covariance :
    lawVariance Q o Y ℓ = covariance Q o Y (ℓ ()) (ℓ ()) := by
  change (energy (Q.driver o (Q.correct o Y)) (ℓ ()) : ℝ) = _
  rw [driver_energy,dir_eval]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem variance_positive (R : Unit → S → A → List ℝ)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hc : circulating Q R) :
    0 < lawVariance Q o Y ℓ := by
  obtain ⟨⟨⟩,i,w,ha,hloop,hp⟩ := hc
  change 0 < (energy (Q.driver o (Q.correct o Y)) (ℓ ()) : ℝ)
  rw [driver_energy]
  apply Q.directional_positive o Y _ ha hloop
  rwa [dir_eval,← Q.read_total Y (ℓ ()) (he ())]

omit [MeasurableSpace E] [BorelSpace E] in
theorem law_cross (z : V) :
    ⟪resource (ContinuousLinearMap.pi ℓ) (lawMap Q o Y),
      prices (lawMap Q o Y) P z⟫_ℝ = Joint.cross Q o Y ℓ P z () := by
  rw [resource_inner]
  exact Joint.drift_eval Q o Y _ (ℓ ())

omit [MeasurableSpace E] [BorelSpace E] in
theorem law_mark (z : V) :
    ‖prices (lawMap Q o Y) P z‖^2 = markVariance Q o Y P z := by
  rw [prices_norm,lawMap,driver_energy,dir_eval]
  rfl

theorem scalar_cost (hv : 0 < lawVariance Q o Y ℓ) :
    cost Q o Y P ℓ (box Unit) = lawVariance Q o Y ℓ / 2 * K (lawFraction Q o Y ℓ P) :=
  pressure_optimum (ContinuousLinearMap.pi ℓ) (lawMap Q o Y) P hv

theorem scalar_cost_above (hv : 0 < lawVariance Q o Y ℓ)
    {t : ℝ} (ht : t < cost Q o Y P ℓ (box Unit)) :
    ∃ z, (z = 0 ∨ 0 < Joint.cross Q o Y ℓ P z ()) ∧
      t < -pressureAt Q o Y ℓ P (box Unit) z := by
  let R := ContinuousLinearMap.pi ℓ
  let D := lawMap Q o Y
  have hn : 0 < ‖resource R D‖^2 := by rw [resource_norm]; exact hv
  have he : cost Q o Y P ℓ (box Unit) = optimum (prices D P) (resource R D) := by
    rw [scalar_cost Q o Y ℓ P hv,optimum,resource_norm]
    rfl
  rw [he] at ht
  obtain ⟨z,hz,hz'⟩ := gain_above (prices D P) (resource R D) hn ht
  refine ⟨z,?_,?_⟩
  · rw [← law_cross]; exact hz
  · rw [pressureAt,pressure_gain _ _ _ hv]; exact hz'

variable (J : E →L[ℝ] ℝ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem scalar_price (z : ℝ) :
    priceMap J z = (z • ContinuousLinearMap.id ℝ ℝ).comp J := by
  ext x
  exact mul_comm (J x) z

omit [MeasurableSpace E] [BorelSpace E] in
theorem scalar_cross (z : ℝ) :
    Joint.cross Q o Y ℓ J z () = z * covariance Q o Y J (ℓ ()) := by
  have he : priceMap J z = z • J := by rw [scalar_price]; rfl
  rw [Joint.cross,he,covariance_eval,covariance_eval]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

theorem one_sided (hv : 0 < lawVariance Q o Y ℓ)
    (hc : 0 ≤ covariance Q o Y J (ℓ ()))
    {t : ℝ} (ht : t < cost Q o Y J ℓ (box Unit)) :
    ∃ z : ℝ, 0 ≤ z ∧ t < -pressureAt Q o Y ℓ J (box Unit) z := by
  obtain ⟨z,hz,hz'⟩ := scalar_cost_above Q o Y ℓ J hv ht
  refine ⟨z,?_,hz'⟩
  rcases hz with rfl|hz
  · exact le_rfl
  · rw [scalar_cross] at hz
    exact le_of_not_gt fun h => hz.not_ge (mul_nonpos_of_nonpos_of_nonneg h.le hc)

theorem one_sided_id (hv : 0 < lawVariance Q o Y ℓ)
    (hc : 0 ≤ covariance Q o Y J (ℓ ()))
    {t : ℝ} (ht : t < cost Q o Y J ℓ (box Unit)) :
    ∃ z : ℝ, 0 ≤ z ∧ t < -fullPressure (ContinuousLinearMap.pi ℓ) (box Unit)
      (lawMap Q o Y) ((z • ContinuousLinearMap.id ℝ ℝ).comp J) := by
  obtain ⟨z,hz,h⟩ := one_sided Q o Y ℓ J hv hc ht
  rw [pressureAt,scalar_price] at h
  exact ⟨z,hz,h⟩

end RenewableSelfRevision.Multiplier

