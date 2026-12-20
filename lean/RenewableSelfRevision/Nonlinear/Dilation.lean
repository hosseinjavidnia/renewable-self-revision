import RenewableSelfRevision.Nonlinear.Scale
import RenewableSelfRevision.Wiener.Scaling

/-! Scale the Brownian event with its preserved law. The survival
probability identity holds for every horizon before taking the loss. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {T a : ℝ} (ha : 0 < a)
include ha

omit [Fintype κ] in
theorem Domain.dilate (h : Domain G) : Domain (Upper.dilate a G) := by
  obtain ⟨γ,hγ,hi⟩ := h.inside
  refine ⟨?_,Upper.dilate_down ha h.down,a*γ,mul_pos ha hγ,?_⟩
  · rw [Upper.dilate_image ha]
    exact h.compact.image (continuous_const.smul continuous_id)
  · rw [Upper.dilate_image ha]
    exact ⟨_,hi,rfl⟩

theorem scaled_ordered (hb : LipschitzWith K b) (ho : Ordered b) : Ordered (scaled a b) := by
  intro T x y w hx hy
  obtain ⟨v,rfl⟩ := reduce_surj ha w
  have he (z : κ → ℝ) : flow (scaled a b) z (reduce a v) = reduce a (flow b (a • z) v) := by
    simpa only [inv_smul_smul₀ ha.ne'] using reduce_flow ha hb (a • z) v
  rw [he,he]
  have h := ho (a • x) (a • y) v (fun j => mul_nonneg ha.le (hx j))
    (fun j => mul_le_mul_of_nonneg_left (hy j) ha.le)
  exact fun t j => mul_le_mul_of_nonneg_left (h _ j) (inv_pos.mpr ha).le

theorem scaled_nonexpansive (hb : LipschitzWith K b) (ho : Nonexpansive b) :
    Nonexpansive (scaled a b) := by
  intro T x y w hx hy
  obtain ⟨v,rfl⟩ := reduce_surj ha w
  have he (z : κ → ℝ) : flow (scaled a b) z (reduce a v) = reduce a (flow b (a • z) v) := by
    simpa only [inv_smul_smul₀ ha.ne'] using reduce_flow ha hb (a • z) v
  rw [he,he]
  have h := ho (a • x) (a • y) v (fun j => mul_nonneg ha.le (hx j))
    (fun j => mul_nonneg ha.le (hy j))
  rw [dist_smul₀,Real.norm_of_nonneg ha.le] at h
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun t => ?_
  rw [reduce_apply,reduce_apply,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr ha).le,
    inv_mul_le_iff₀ ha]
  exact (ContinuousMap.dist_apply_le_dist _).trans h

theorem reduce_live (hb : LipschitzWith K b) (w : Path κ (a^2*T)) :
    reduce a w ∈ live (scaled a b) G T 0 ↔
      w ∈ live b (Upper.dilate a G) (a^2*T) 0 := by
  have h := reduce_flow ha hb 0 w
  rw [smul_zero] at h
  constructor
  · intro hw t
    obtain ⟨s,rfl⟩ := Upper.stretch_surj ha t
    have hu := hw s
    rw [h] at hu
    exact hu
  · intro hw t
    rw [h]
    exact hw _

theorem prob_scale (hb : LipschitzWith K b) (hg : IsClosed G) (T : ℝ) :
    prob D b (Upper.dilate a G) (a^2*T) = prob D (scaled a b) G T := by
  let r : ℝ≥0 := ⟨a^2,sq_nonneg a⟩
  have hr : 0 < r := NNReal.coe_lt_coe.mp (sq_pos_of_pos ha)
  have he := rescale_law D hr
  rw [show (r:ℝ)=a^2 from rfl,Real.sqrt_sq ha.le] at he
  rw [prob_event D hb (Upper.dilate_closed hg),prob_event D (scaled_lip a hb) hg,
    ← he.measureReal_preimage
      (event_measurable 0 (scaled_lip a hb) hg T).nullMeasurableSet]
  congr 1
  ext w
  exact (reduce_live ha hb (G:=G) (T:=T) (restrictPath _ w)).symm

theorem loss_scale [DecidableEq ι] (hs : Function.Surjective D) (hb : LipschitzWith K b)
    (ho : Ordered b) (hg : Domain G) :
    loss D b (Upper.dilate a G) = loss D (scaled a b) G / a^2 := by
  have he := (loss_limit D hs hb ho (hg.dilate ha)).comp
    (tendsto_id.const_mul_atTop (sq_pos_of_pos ha))
  refine tendsto_nhds_unique he ?_
  refine Tendsto.congr' ?_ ((loss_limit D hs (scaled_lip a hb) (scaled_ordered ha hb ho)
    hg).div_const (a^2))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  simp only [Function.comp_apply,id_eq,prob_scale D ha hb hg.compact.isClosed]
  field_simp

end RenewableSelfRevision.Nonlinear
