import RenewableSelfRevision.HistoricalSignalAudit.Durations
import Mathlib.Topology.Instances.RatLemmas

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Occurrence
open Set HistoricalInformation Filter Topology
open scoped Classical

theorem unanchored :
    (∀ y : ℚ,y ≠ 0 → ¬Joined (0:ℚ) y) ∧
    (∀ f : ℚ → Bool,Continuous f → (∀ y,y ≠ 0 → f y=true) → f 0=true) := by
  constructor
  · intro y hy hj
    let P := hj.somePath
    have hh := isPreconnected_range P.continuous
    have he := hh.subsingleton (mem_range_self 0) (mem_range_self 1)
    exact hy (by simpa using he.symm)
  intro f hf h
  have he : f = (fun _ => true) := equalizer (dense_compl_singleton 0)
    hf continuous_const (fun x hx => h _ hx)
  rw [he]

def grade (x : ℝ) : ℝ × ℝ := if 0 < x then (2,x) else (0,0)

theorem score {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (grade x).2=x := by
  rcases hx.1.eq_or_lt with he|he
  · simp [←he,grade]
  simp [grade,he]

theorem graded :
    LipschitzOnWith 1 (fun x => (grade x).2) (Icc 0 1) ∧
    (∀ x ∈ Ioc (0:ℝ) 1,dist (grade 0) (grade x)=2) ∧
    Tendsto (fun x => (grade x).2) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨?_,?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp [score hx,score hy]
  · intro x hx
    simp [grade,hx.1,Prod.dist_eq,Real.dist_eq,abs_of_pos hx.1]
    linarith [hx.2]
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [grade,show 0 < x from hx]

def label (x : ℝ) := decide (0 < x)

theorem separated : ContinuousOn label (Icc (-1/2:ℝ) (1/2) \ {0}) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hh : x ≠ 0 := hx.2
  rcases lt_or_gt_of_ne hh with h|h
  · apply (continuousAt_const (y:=false)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    simp [label,not_lt.mpr (le_of_lt (show z < 0 from hz))]
  apply (continuousAt_const (y:=true)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with z hz
  simp [label,show 0 < z from hz]

theorem noUniform (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ Icc (-1/2:ℝ) (1/2) \ {0},∃ y ∈ Icc (-1/2:ℝ) (1/2) \ {0},
    dist x y < r ∧ label x ≠ label y := by
  let z := min (r/4) (1/2)
  have hc : 0 < z := by unfold z;positivity
  have he : z ≤ r/4 := min_le_left _ _
  have hu : z ≤ 1/2 := min_le_right _ _
  refine ⟨-z,⟨⟨by linarith,by linarith⟩,neg_ne_zero.mpr hc.ne'⟩,z,
    ⟨⟨by linarith,hu⟩,hc.ne'⟩,?_,?_⟩
  · rw [Real.dist_eq,abs_lt]
    constructor <;>linarith
  simp [label,hc,show ¬ 0 < -z by linarith]

end RenewableSelfRevision.HistoricalSignalAudit.Occurrence
