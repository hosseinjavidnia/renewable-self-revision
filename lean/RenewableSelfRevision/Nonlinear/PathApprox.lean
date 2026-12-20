import RenewableSelfRevision.Nonlinear.Sandwich
import Mathlib.Topology.MetricSpace.Thickening

/-! A sampled path has exactly the same successive differences as
the canonical compact-grid approximation. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology Metric
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {T ε : ℝ} (hT : 0 ≤ T) {n j : ℕ}
  (x : κ → ℝ) (w : FullPath κ)

def slice (ht : 0 ≤ T) (n : ℕ) : ℝ≥0 := ⟨T/n,div_nonneg ht (Nat.cast_nonneg _)⟩

theorem grid_slice (hn : 0 < n) (hj : j ≤ n) :
    timePoint (grid hT n j) = j * slice hT n := by
  apply NNReal.eq
  simp only [timePoint,grid_eq hT hn hj,NNReal.coe_mul,NNReal.coe_natCast,slice]
  rfl

theorem run_eq (b : (κ → ℝ) → (κ → ℝ)) (hn : 0 < n) (hj : j ≤ n) :
    run (slice hT n) b x w j = approx hT n b x (restrictPath T w) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,approx,ih (by omega)]
    simp only [restrictPath,ContinuousMap.coe_mk,grid_slice hT hn hj,grid_slice hT hn (Nat.le_of_succ_le hj)]
    rfl

def event (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (T : ℝ) (x : κ → ℝ) :=
  restrictPath T ⁻¹' live b G T x

theorem event_measurable (hb : LipschitzWith K b) (hG : IsClosed G) (T : ℝ) :
    MeasurableSet (event b G T x) :=
  (restrictPath_measurable T) (live_closed hb hG _ _).measurableSet

theorem prob_event (hb : LipschitzWith K b) (hG : IsClosed G) (T : ℝ) :
    prob D b G T = (law D).real (event b G T 0) := by
  rw [prob,window,Measure.real,Measure.map_apply (restrictPath_measurable _)
    (live_closed hb hG _ _).measurableSet]
  rfl

theorem approx_inside (hb : LipschitzWith K b) (hx : 0 ≤ x) (he : 0 < ε)
    (hw : w ∈ event b G T x) :
    ∀ᶠ n in atTop, w ∈ survives (slice hT n) b (cthickening ε G) n x := by
  filter_upwards [approx_limit hT (restrictPath T w) hb hx he,eventually_gt_atTop (0:ℕ)]
    with n hn hn' j hj
  rw [run_eq hT x w b hn' hj]
  exact mem_cthickening_of_dist_le _ _ _ _ (hw _) (hn.1 j hj).le

theorem approx_outside (hb : LipschitzWith K b) (hx : 0 ≤ x) (hG : IsClosed G)
    (hw : w ∉ event b G T x) :
    ∀ᶠ n in atTop, w ∉ survives (slice hT n) b G n x := by
  change ¬∀ s, flow b x (restrictPath T w) s ∈ G at hw
  push Not at hw
  obtain ⟨s,hs⟩ := hw
  obtain ⟨ε,he,hu⟩ := Metric.isOpen_iff.mp hG.isOpen_compl _ hs
  filter_upwards [approx_limit hT (restrictPath T w) hb hx he,eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro h
  obtain ⟨i,hi,hu'⟩ := hn.2.1 s
  have hh := h i hi
  rw [run_eq hT x w b hn' hi] at hh
  exact hu hu' hh

end RenewableSelfRevision.Nonlinear
