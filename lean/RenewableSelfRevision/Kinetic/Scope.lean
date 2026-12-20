import RenewableSelfRevision.Kinetic.Guard
import RenewableSelfRevision.Kinetic.PrecisionResult
import RenewableSelfRevision.Renewal.Series

/-! Boundary cases for the statistical and repeated-use claims. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Learning Predictor MeasureTheory Set Real Filter Topology
open scoped ENNReal

theorem unrelated {t h ε : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (he : 0 < ε) :
    ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ repair k₁ h t < ε ∧ 1-ε < repair k₂ h t := by
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    ((repair_large hh ht).eventually (lt_mem_nhds (sub_lt_self 1 he)))).exists
  refine ⟨ε/(2*t),k,by positivity,hk,(race_upper (by positivity) hh ht.le).trans_lt ?_,hk'⟩
  field_simp
  linarith

theorem arbitrary_budget {l H ε δ α η J : ℝ}
    (hl : 0 < l) (hu : l ≤ H) (he : 0 < ε) (hd : 0 < δ)
    (ha : 0 < α) (hη : 0 < η) (hJ : 1 ≤ J) :
    ∃ a b : ℝ, a ∈ Ioc 0 α ∧ b ∈ Ioc 0 η ∧ a < 1 ∧ b < 1 ∧
    ∃ T : Precision.Timer l H ε δ (log (2*J/a)) b J,
      ∀ r ∈ Icc l H, ∀ p ∈ Ioo (0:ℝ) 1,
        ∃ B : Set (Precision.Trial T.count), MeasurableSet B ∧
          0 < (Precision.law T.count (r*p) (r*(1-p))).real B ∧
          ∀ z ∈ B, T.correct (r*p) (r*(1-p)) z := by
  have ha' : min α (1/2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hb' : min η (1/2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨_,_,⟨by positivity,min_le_left _ _⟩,⟨by positivity,min_le_left _ _⟩,ha',hb',?_⟩
  obtain ⟨T,_,hT⟩ := Precision.affordable hl hu he hd (by positivity) ha'.le
    (by positivity) hb'.le hJ
  exact ⟨T,hT⟩

theorem diffuse_endpoint :
    ∃ ν : Measure ℝ, ν Set.univ = 1 ∧ ∀ x : ℝ, ν {x} = 0 := by
  refine ⟨volume.restrict (Icc 0 1),by simp,fun x => ?_⟩
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (measure_singleton x)

theorem stops :
    let K := fun (_ _ : Unit) => (1:ℝ)/2
    let u := fun (_ : Unit) => (1:ℝ)
    (∀ n, 0 < Renewal.mass u K n) ∧ Tendsto (Renewal.mass u K) atTop (𝓝 0) := by
  intro K u
  have he (n : ℕ) : Renewal.tailWeight K n () = ((1:ℝ)/2)^n := by
    induction n with
    | zero => simp [Renewal.tailWeight]
    | succ n ih =>
      rw [Renewal.tailWeight,pow_succ']
      simpa only [Fintype.sum_unique,ih] using
        (show K () () * Renewal.tailWeight K n () = 1/2 * ((1:ℝ)/2)^n by rw [ih])
  have hu : Renewal.mass u K = fun n => ((1:ℝ)/2)^n := by
    funext n
    simpa [Renewal.mass,u] using he n
  rw [hu]
  exact ⟨fun n => by positivity,tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩

end RenewableSelfRevision.Kinetic
