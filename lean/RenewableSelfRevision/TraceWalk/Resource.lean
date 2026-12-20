import RenewableSelfRevision.TraceWalk.Physical
import RenewableSelfRevision.Trace.Covariance

/-! Equality with the prescribed Gaussian window and pressure, including
the normalization for a general resource drift vector. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law Coefficient Lower Filter Topology
open scoped Classical

variable {S A E ι : Type*} [Fintype S] [Fintype A] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ T : ℝ} (h : Trace.Independent Q o Y ℓ) (hg : Joint.Geometry G γ)

abbrev res := (ContinuousLinearMap.pi ℓ).comp (lawMap Q o Y)

include h

theorem resource_diagonal :
    Diagonal (Trace.variance Q o Y ℓ) (res Q o Y ℓ) := by
  apply (diagonal_iff _ _).mpr
  intro i j
  change ℓ j (Wiener.drift (lawMap Q o Y) (ℓ i)) = _
  rw [Joint.drift_eval]
  by_cases he : i = j
  · subst i; simp [Trace.variance]
  · simp [h.2 i j he,Pi.single_eq_of_ne he]

abbrev payment := (rate (Trace.variance Q o Y ℓ) m).comp (ContinuousLinearMap.pi ℓ)

theorem resource_drift :
    (ContinuousLinearMap.pi ℓ) (Wiener.drift (lawMap Q o Y) (payment Q o Y ℓ m)) = m :=
  rate_drift _ m _ (resource_diagonal Q o Y ℓ h) h.1

theorem resource_energy :
    (Wiener.energy (lawMap Q o Y) (payment Q o Y ℓ m) : ℝ) / 2 =
      factor (Trace.variance Q o Y ℓ) m :=
  by
    rw [factor,← rate_energy _ m _ (resource_diagonal Q o Y ℓ h) h.1,
      Wiener.energy_real,Wiener.energy_real]
    congr 1

variable [MeasurableSpace E] [BorelSpace E]
include hg

theorem resource_pos (ht : 0 ≤ T) :
    0 < survival (res Q o Y ℓ) m G T 0 := by
  have hh := Upper.drift_survival_pos (ContinuousLinearMap.pi ℓ) G (lawMap Q o Y)
    (payment Q o Y ℓ m) hg.down hg.nn hg.compact.isClosed hg.pos hg.box ht
  rw [resource_drift Q o Y ℓ m h] at hh
  exact hh

theorem tilted_pos (ht : 0 ≤ T) :
    0 < tilted (res Q o Y ℓ) (Trace.variance Q o Y ℓ) m G T 0 :=
  mul_pos (Real.exp_pos _) (resource_pos Q o Y ℓ m h hg ht)

theorem resource_loss :
    Joint.loss Q o Y ℓ G m = factor (Trace.variance Q o Y ℓ) m -
      Upper.fullPressure (ContinuousLinearMap.pi ℓ) G (lawMap Q o Y) (payment Q o Y ℓ m) := by
  have hh := Upper.drift_loss_limit (ContinuousLinearMap.pi ℓ) G (lawMap Q o Y)
    (payment Q o Y ℓ m) hg.down hg.nn hg.compact.isClosed hg.pos hg.box
  rw [resource_drift Q o Y ℓ m h,resource_energy Q o Y ℓ m h] at hh
  exact hh.limUnder_eq

theorem tilted_limit :
    Tendsto (fun t => Real.log
      (tilted (res Q o Y ℓ) (Trace.variance Q o Y ℓ) m G t 0) / t) atTop
      (𝓝 (-Joint.loss Q o Y ℓ G m + factor (Trace.variance Q o Y ℓ) m)) := by
  rw [resource_loss Q o Y ℓ m h hg,neg_sub,sub_add_cancel]
  apply (Upper.full_limit (ContinuousLinearMap.pi ℓ) G (lawMap Q o Y)
    (payment Q o Y ℓ m) hg.down hg.nn hg.compact.isClosed hg.pos hg.box).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Upper.pressure_identity _ _ _ _ ht hg.compact.isClosed,
    resource_drift Q o Y ℓ m h,tilted,← resource_energy Q o Y ℓ m h,mul_div_assoc]
  rfl




end RenewableSelfRevision.TraceWalk
