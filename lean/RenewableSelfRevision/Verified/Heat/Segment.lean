import RenewableSelfRevision.Verified.Heat.Fold

/-! Construction of the actual positive conservative contraction semigroup
on continuous data on a compact segment, including zero time. -/
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal
variable {L D : ℝ} (h : 0 < L)

def action (hL : 0 < L) (v : ℝ≥0) (f : Data L) : Data L :=
  ⟨fun x => average hL v f x,
  (average_cont hL f).comp (continuous_const.prodMk continuous_subtype_val)⟩

theorem action_add (v : ℝ≥0) (f g : Data L) :
    action h v (f+g) = action h v f + action h v g := by
  ext x
  exact integral_add (integrable h v f x) (integrable h v g x)

theorem action_smul (v : ℝ≥0) (a : ℝ) (f : Data L) :
    action h v (a • f) = a • action h v f := by
  ext x
  exact integral_const_mul a (fun z => f (fold h ((x:ℝ)+z)))

def linear (hL : 0 < L) (v : ℝ≥0) : Data L →ₗ[ℝ] Data L where
  toFun := action hL v
  map_add' := action_add hL v
  map_smul' := action_smul hL v

def op (hL : 0 < L) (v : ℝ≥0) : Data L →L[ℝ] Data L :=
  (linear hL v).mkContinuous 1 (by
    intro f
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun x => average_bound hL v f x))

theorem op_apply (v : ℝ≥0) (f : Data L) (x : Segment L) :
    op h v f x = average h v f x := rfl

theorem op_zero (f : Data L) : op h 0 f = f := by
  ext x
  simp [op_apply,average]

theorem op_comp (v w : ℝ≥0) (f : Data L) : op h v (op h w f) = op h (v+w) f := by
  ext x
  rw [op_apply,op_apply,average_sum]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  exact average_scale h w f ((x:ℝ)+z)

theorem op_one (v : ℝ≥0) : op h v 1 = 1 := by
  ext x
  simp [op_apply,average]

theorem op_pos (v : ℝ≥0) (f : Data L) (hf : ∀ x, 0 ≤ f x) (x : Segment L) :
    0 ≤ op h v f x := integral_nonneg (fun _ => hf _)

theorem op_strong (f : Data L) : Continuous (fun v => op h v f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (average_cont h f).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))

def intervalHeat (hl : 0 < L) (hd : 0 < D) : Heat (Segment L) where
  T t := op hl (2*D*t).toNNReal
  zero f := by simp [op_zero]
  comp s t hs ht f := by
    rw [op_comp, mul_add, Real.toNNReal_add (by positivity) (by positivity)]
  pos t _ := op_pos hl _
  one t _ := op_one hl _
  strong f := (op_strong hl f).comp (by fun_prop)

theorem formula (hd : 0 < D) (t : ℝ) (f : Data L) (x : Segment L) :
    (intervalHeat h hd).T t f x =
      ∫ z, f (fold h ((x:ℝ)+z)) ∂gaussianReal 0 (2*D*t).toNNReal := rfl

end RenewableSelfRevision.Neumann

