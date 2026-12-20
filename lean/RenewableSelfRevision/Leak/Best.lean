import RenewableSelfRevision.Leak.Penalty

/-! Compact maximization of the surviving exponential over initial
deficits. The maximizer may depend on the entire segment. This relaxation
is used only for the upper estimate. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology MeasureTheory Real
open scoped NNReal Classical

def starts (ℓ a T : ℝ) (w : Noise) :=
  {x | x ∈ box a ∧ w ∈ event (drain ℓ) (box a) T x}

def best (ℓ a z : ℝ) {T : ℝ} (ht : 0 ≤ T) (w : Noise) :=
  if _h : (starts ℓ a T w).Nonempty then
    exp (-(z*sInf ((fun x => penalty ℓ a ht x w) '' starts ℓ a T w))) else 0

variable {ℓ a T z : ℝ} {w : Noise} {x : Unit → ℝ}
  (ht : 0 ≤ T) (hl : 0 ≤ ℓ) (hz : 0 ≤ z)
include hl

theorem path_continuous (T : ℝ) :
    Continuous (fun p : (Unit → ℝ) × Noise => flow (drain ℓ) p.1 (restrictPath T p.2)) := by
  let f : C(Time T,ℝ≥0) := ⟨timePoint,by unfold timePoint; fun_prop⟩
  have hc : Continuous (restrictPath (E:=Unit → ℝ) T) := ContinuousMap.continuous_precomp f
  exact (flow_continuous (drain_lip hl)).comp (continuous_fst.prodMk (hc.comp continuous_snd))

theorem starts_closed (a T : ℝ) :
    IsClosed {p : (Unit → ℝ) × Noise | p.1 ∈ starts ℓ a T p.2} := by
  change IsClosed {p : (Unit → ℝ) × Noise | p.1 ∈ box a ∧
    ∀ t, flow (drain ℓ) p.1 (restrictPath T p.2) t ∈ box a}
  rw [setOf_and,setOf_forall]
  refine IsClosed.inter (isClosed_Icc.preimage continuous_fst) (isClosed_iInter fun t => ?_)
  exact isClosed_Icc.preimage ((continuous_eval_const t).comp (path_continuous hl T))

theorem starts_compact (a T : ℝ) (w : Noise) : IsCompact (starts ℓ a T w) :=
  (show IsCompact (box a) from isCompact_Icc).of_isClosed_subset
    ((starts_closed hl a T).preimage (continuous_id.prodMk (continuous_const (y:=w))))
    (fun _ hx => hx.1)

include ht

theorem penalty_continuous (a : ℝ) :
    Continuous (fun p : (Unit → ℝ) × Noise => penalty ℓ a ht p.1 p.2) := by
  have he : Continuous (fun p : (Unit → ℝ) × Noise => terminal ℓ ht p.1 p.2) :=
    (continuous_eval_const _).comp (path_continuous hl _)
  unfold penalty change
  fun_prop

theorem penalty_fixed (a : ℝ) (w : Noise) : Continuous (fun x => penalty ℓ a ht x w) := by
  have hc : Continuous (fun x : Unit → ℝ => (x,w)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using (penalty_continuous ht hl a).comp hc

theorem best_exact (h : (starts ℓ a T w).Nonempty) :
    ∃ x ∈ starts ℓ a T w, ∀ z, best ℓ a z ht w = exp (-(z*penalty ℓ a ht x w)) := by
  have hc : Continuous (fun x => penalty ℓ a ht x w) :=
    penalty_fixed ht hl a w
  obtain ⟨x,hx,he⟩ := ((starts_compact hl a T w).image hc).sInf_mem (h.image _)
  exact ⟨x,hx,fun z => by rw [best,dif_pos h,← he]⟩

omit hl in
theorem best_nn (ℓ a z : ℝ) (w : Noise) : 0 ≤ best ℓ a z ht w := by
  unfold best
  split <;> positivity

include hz

theorem best_lower (hx : x ∈ starts ℓ a T w) :
    exp (-(z*penalty ℓ a ht x w)) ≤ best ℓ a z ht w := by
  have hc : Continuous (fun x => penalty ℓ a ht x w) :=
    penalty_fixed ht hl a w
  rw [best,dif_pos (show (starts ℓ a T w).Nonempty from ⟨x,hx⟩),exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (csInf_le ((starts_compact hl a T w).image hc).bddBelow
    ⟨x,hx,rfl⟩) hz

theorem best_upper (a : ℝ) (w : Noise) : best ℓ a z ht w ≤ 1 := by
  by_cases h : (starts ℓ a T w).Nonempty
  · obtain ⟨x,hx,he⟩ := best_exact ht hl h
    rw [he,exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hz (penalty_nn ht hl hx.2))
  rw [best,dif_neg h]
  exact zero_le_one

theorem best_measurable (a : ℝ) : Measurable (best ℓ a z ht) := by
  refine measurable_of_Ici fun r => ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [show (best ℓ a z ht) ⁻¹' Ici r = univ from eq_univ_of_forall
      fun w => hr.trans (best_nn ht ℓ a z w)]
    exact MeasurableSet.univ
  let S := {p : (Unit → ℝ) × Noise | p.1 ∈ starts ℓ a T p.2 ∧ r ≤ exp (-(z*penalty ℓ a ht p.1 p.2))}
  have hc : IsClosed S := by
    exact (starts_closed hl a T).inter (isClosed_le continuous_const
      (continuous_const.mul (penalty_continuous ht hl a)).neg.rexp)
  letI : CompactSpace (box a) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : (box a) × Noise → (Unit → ℝ) × Noise := fun p => (p.1.val,p.2)
  have he : best ℓ a z ht ⁻¹' Ici r = Prod.snd '' (f ⁻¹' S) := by
    ext w
    constructor
    · intro hw
      change r ≤ best ℓ a z ht w at hw
      by_cases h : (starts ℓ a T w).Nonempty
      · obtain ⟨x,hx,he⟩ := best_exact ht hl h
        rw [he] at hw
        exact ⟨(⟨x,hx.1⟩,w),⟨hx,hw⟩,rfl⟩
      rw [best,dif_neg h] at hw
      exact (hr.not_ge hw).elim
    · rintro ⟨⟨x,w⟩,⟨hx,he⟩,rfl⟩
      exact he.trans (best_lower ht hl hz hx)
  rw [he]
  exact (isClosedMap_snd_of_compactSpace _ (hc.preimage
    (by unfold f; fun_prop : Continuous f))).measurableSet

end RenewableSelfRevision.Leak
