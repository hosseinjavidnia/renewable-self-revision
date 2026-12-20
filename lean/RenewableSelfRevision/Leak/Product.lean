import RenewableSelfRevision.Leak.Best

/-! The terminal correction makes the exponent additive on concatenated
segments. The maximum over all legal starts is submultiplicative. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology MeasureTheory Real
open scoped NNReal Classical

def average (ℓ a z : ℝ) {T : ℝ} (ht : 0 ≤ T) := ∫ w, best ℓ a z ht w ∂law D

variable {ℓ a T S z : ℝ} {w v : Noise} {x : Unit → ℝ}
  (hs : 0 ≤ S) (ht : 0 ≤ T) (hl : 0 ≤ ℓ) (hz : 0 ≤ z)
include hs ht hl

theorem penalty_add (hx : 0 ≤ x) :
    penalty ℓ a (add_nonneg hs ht) x (splice S.toNNReal (w,v)) =
      penalty ℓ a hs x w + penalty ℓ a ht (terminal ℓ hs x w) v := by
  have he : terminal ℓ (add_nonneg hs ht) x (splice S.toNNReal (w,v)) =
      terminal ℓ ht (terminal ℓ hs x w) v :=
    flow_after x w v (drain_lip hl) hx hs ht (lastTime ht)
  have hc : change (S+T) (splice S.toNNReal (w,v)) = change S w + change T v :=
    congrFun (Coefficient.splice_last w v hs ht) ()
  rw [penalty,he,hc,penalty,penalty]
  ring

include hz

theorem best_submul (a : ℝ) (w v : Noise) :
    best ℓ a z (add_nonneg hs ht) (splice S.toNNReal (w,v)) ≤
      best ℓ a z hs w * best ℓ a z ht v := by
  by_cases h : (starts ℓ a (S+T) (splice S.toNNReal (w,v))).Nonempty
  · obtain ⟨x,hx,he⟩ := best_exact (add_nonneg hs ht) hl h
    obtain ⟨hu,hv⟩ := (splice_event x w v (drain_lip hl) hx.1.1 hs ht).mp hx.2
    have hu' : x ∈ starts ℓ a S w := ⟨hx.1,hu⟩
    have hv' : terminal ℓ hs x w ∈ starts ℓ a T v := ⟨hu _,hv⟩
    rw [he,penalty_add hs ht hl hx.1.1,mul_add,neg_add,exp_add]
    exact mul_le_mul (best_lower hs hl hz hu') (best_lower ht hl hz hv')
      (exp_pos _).le (best_nn hs _ _ _ _)
  rw [best,dif_neg h]
  exact mul_nonneg (best_nn hs _ _ _ _) (best_nn ht _ _ _ _)

omit hs in
theorem best_int (a : ℝ) : Integrable (best ℓ a z ht) (law D) := by
  refine Integrable.mono' (integrable_const (1:ℝ)) (best_measurable ht hl hz a).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (best_nn ht _ _ _ _)]
  exact best_upper ht hl hz a w

theorem average_submul (a : ℝ) :
    average ℓ a z (add_nonneg hs ht) ≤ average ℓ a z hs * average ℓ a z ht := by
  have h := splice_law D S.toNNReal
  have he := integral_map (μ:=(law D).prod (law D)) h.measurable.aemeasurable
    (best_measurable (add_nonneg hs ht) hl hz a).aestronglyMeasurable
  rw [h.map_eq] at he
  rw [average,average,average,he,← integral_prod_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => best_nn _ _ _ _ _)
    ((best_int hs hl hz a).mul_prod (best_int ht hl hz a))
    (Eventually.of_forall fun p => best_submul hs ht hl hz a p.1 p.2)

omit hs ht in
theorem average_iterate (a : ℝ) (n : ℕ) :
    average ℓ a z (Nat.cast_nonneg n) ≤ average ℓ a z zero_le_one ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    have he := integral_mono (best_int (Nat.cast_nonneg 0) hl hz a)
      (integrable_const (1:ℝ)) (best_upper (Nat.cast_nonneg 0) hl hz a)
    simpa [average] using he
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 ≤ average ℓ a z zero_le_one :=
      integral_nonneg (fun _ => best_nn _ _ _ _ _)
    have h := (average_submul (Nat.cast_nonneg n) zero_le_one hl hz a).trans
      (mul_le_mul_of_nonneg_right ih hp)
    simpa using h

end RenewableSelfRevision.Leak
