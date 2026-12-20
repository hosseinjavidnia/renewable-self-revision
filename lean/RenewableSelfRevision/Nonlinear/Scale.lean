import RenewableSelfRevision.Nonlinear.Strict
import RenewableSelfRevision.Upper.Dilate

/-! Space-time scaling of the pathwise equation and the reflected
initial-state comparisons. The drift is transformed at the scaled state. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology intervalIntegral
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {K : ℝ≥0}
  {b : (κ → ℝ) → (κ → ℝ)} {T a : ℝ} (ha : 0 < a)

def scaled (a : ℝ) (b : (κ → ℝ) → (κ → ℝ)) (x : κ → ℝ) := a • b (a • x)

theorem scaled_lip (a : ℝ) (hb : LipschitzWith K b) :
    LipschitzWith ⟨a^2*K,by positivity⟩ (scaled a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [scaled,scaled,dist_smul₀,NNReal.coe_mk]
  refine (mul_le_mul_of_nonneg_left (hb.dist_le_mul ..) (norm_nonneg _)).trans_eq ?_
  rw [dist_smul₀,Real.norm_eq_abs]
  calc
    _ = |a|^2*(K:ℝ)*dist x y := by ring
    _ = _ := by rw [sq_abs]

def reduce (a : ℝ) (w : Path κ (a^2*T)) : Path κ T :=
  ⟨fun t => a⁻¹ • w (Upper.stretch a t),by unfold Upper.stretch; fun_prop⟩

omit [Fintype κ] in
theorem reduce_apply (w : Path κ (a^2*T)) (s : Time T) :
    reduce a w s = a⁻¹ • w (Upper.stretch a s) := rfl

include ha

omit [Fintype κ] in
theorem reduce_surj : Function.Surjective (reduce (κ:=κ) (T:=T) a) := by
  intro w
  let f (s : Time (a^2*T)) : Time T :=
    ⟨s.val/a^2,div_nonneg s.property.1 (sq_nonneg _),
      (div_le_iff₀ (by positivity)).mpr (s.property.2.trans_eq (mul_comm ..))⟩
  refine ⟨⟨fun s => a • w (f s),by unfold f; fun_prop⟩,?_⟩
  apply ContinuousMap.ext
  intro t
  have he : f (Upper.stretch a t) = t := Subtype.ext (mul_div_cancel_left₀ _
    (sq_pos_of_pos ha).ne')
  simp only [reduce_apply,ContinuousMap.coe_mk,he,inv_smul_smul₀ ha.ne']

theorem reduce_reflect (x : κ → ℝ) (w : Path κ (a^2*T)) :
    reflect (a⁻¹ • x) (reduce a w) = reduce a (reflect x w) := by
  ext t i
  have he (r : Time T) : reduce a w r i = a⁻¹*w (Upper.stretch a r) i := rfl
  change _ = a⁻¹*reflect x w (Upper.stretch a t) i
  apply le_antisymm
  · have hh := (reflect_le x w (Upper.stretch a t) i _).mp le_rfl
    rw [reflect_le,Pi.smul_apply,smul_eq_mul,he,← mul_add]
    refine ⟨mul_le_mul_of_nonneg_left hh.1 (inv_pos.mpr ha).le,?_⟩
    intro s hs
    rw [he,← mul_sub]
    exact mul_le_mul_of_nonneg_left (hh.2 _ ((Upper.stretch_order ha s t).mpr hs))
      (inv_pos.mpr ha).le
  · have hh := (reflect_le (a⁻¹ • x) (reduce a w) t i _).mp le_rfl
    rw [inv_mul_le_iff₀ ha,reflect_le]
    constructor
    · have h := hh.1
      rw [Pi.smul_apply,smul_eq_mul,he,← mul_add,inv_mul_le_iff₀ ha] at h
      exact h
    · intro s hs
      obtain ⟨r,rfl⟩ := Upper.stretch_surj ha s
      have h := hh.2 r ((Upper.stretch_order ha r t).mp hs)
      rw [he,he,← mul_sub,inv_mul_le_iff₀ ha] at h
      exact h

theorem reduce_integral (hb : LipschitzWith K b) (v : Path κ (a^2*T)) :
    integ (scaled a b) (reduce a v) = reduce a (integ b v) := by
  apply ContinuousMap.ext
  intro s
  rw [integ_apply _ _ (scaled_lip a hb).continuous,reduce_apply,integ_apply _ _ hb.continuous]
  have hi := integral_comp_mul_left (a:=(0:ℝ)) (b:=s.val)
    (fun r => b (extend v r)) (sq_pos_of_pos ha).ne'
  rw [mul_zero] at hi
  calc
    _ = ∫ t in (0:ℝ)..s.val, a • b (extend v (a^2*t)) := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le s.property.1] at ht
      have hu : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans s.property.2⟩
      have hu' : a^2*t ∈ Icc 0 (a^2*T) := (Upper.stretch a ⟨t,hu⟩).property
      dsimp only
      rw [scaled,extend_mem _ _ hu,reduce_apply,smul_inv_smul₀ ha.ne',extend_mem _ _ hu']
      rfl
    _ = _ := by
      rw [intervalIntegral.integral_smul,hi,smul_smul,show a*(a^2)⁻¹ = a⁻¹ by field_simp]
      rfl

theorem reduce_flow (hb : LipschitzWith K b) (x : κ → ℝ) (w : Path κ (a^2*T)) :
    flow (scaled a b) (a⁻¹ • x) (reduce a w) = reduce a (flow b x w) := by
  symm
  apply flow_unique _ _ _ (scaled_lip a hb)
  rw [Solves,picard,reduce_integral ha hb]
  have he : center (reduce a w) + reduce a (integ b (flow b x w)) =
      reduce a (center w+integ b (flow b x w)) := by
    apply ContinuousMap.ext
    intro t
    have ht := t.property.1.trans t.property.2
    have ht' := mul_nonneg (sq_nonneg a) ht
    rw [ContinuousMap.add_apply,center_apply,extend_mem _ _ ⟨le_rfl,ht⟩,reduce_apply,
      reduce_apply,reduce_apply,reduce_apply,ContinuousMap.add_apply,center_apply,
      extend_mem _ _ ⟨le_rfl,ht'⟩,smul_add,smul_sub]
    rw [show Upper.stretch a (⟨0,le_rfl,ht⟩ : Time T) =
      (⟨0,le_rfl,ht'⟩ : Time (a^2*T)) from Subtype.ext (mul_zero _)]
  rw [he,reduce_reflect ha,← flow_eq x w hb]

end RenewableSelfRevision.Nonlinear
