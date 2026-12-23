import RenewableSelfRevision.Paired.Diagnostic
import RenewableSelfRevision.Paired.Rejected
import RenewableSelfRevision.Spill.Mean

/-! Conditional means for the projected and observed shortfalls, with
population weights. The time threshold may depend on the capacity. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Spill Markov Filter Topology
open scoped Classical

variable (d : Design)

def observed (B : ℝ) (i : Unit) (w : List d.Letter) : ℝ :=
  -centeredMark d.law d.signal revision B i w

theorem observed_eq (B : ℝ) (i : Unit) {w : List d.Letter} (hn : 0 < w.length) :
    observed d B i w = B * (1/2 - d.count w / w.length) := by
  have hp : (w.length : ℝ) ≠ 0 := by positivity
  rw [observed, centeredMark, d.count_centered, smul_eq_mul]
  field_simp
  ring

def projectedShortfall (r : Rule) (B : ℝ) (i : Unit) (w : List (design r).Letter) : ℝ :=
  let u := scaled (design r).law (design r).posting
  project (weights r) (u true B i w, u false B i w)

theorem projected_eq (r : Rule) (B : ℝ) (w : List (design r).Letter) :
    projectedShortfall r B () w = B / w.length * project (weights r) ((design r).rejections w) :=
  (design r).scaled_project (weights r) B w

private theorem combine {x y : ℝ → Unit → List d.Letter → ℝ} {a b : ℝ}
    (hx : meanLimit d.law d.ready x a) (hy : meanLimit d.law d.ready y b)
    (u v : ℝ) :
    meanLimit d.law d.ready (fun B i w => u * x B i w + v * y B i w) (u*a + v*b) := by
  intro δ hδ
  let ε := δ / (1 + |u| + |v|)
  have hp : 0 < ε := by unfold ε; positivity
  filter_upwards [hx ε hp, hy ε hp] with B h₁ h₂
  filter_upwards [h₁, h₂] with n hx' hy' i
  refine ⟨(hx' i).1, ?_⟩
  have eq :
      conditionalMean d.law d.ready (fun b i w => u * x b i w + v * y b i w) B i n =
      u * conditionalMean d.law d.ready x B i n + v * conditionalMean d.law d.ready y B i n := by
    simp only [conditionalMean, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [eq, Real.norm_eq_abs]
  have hx'' := (hx' i).2
  have hy'' := (hy' i).2
  rw [Real.norm_eq_abs] at hx'' hy''
  have hs : (1 + |u| + |v|) * ε = δ := mul_div_cancel₀ _ (by positivity)
  have he (X Y : ℝ) : u*X + v*Y - (u*a + v*b) = u*(X-a) + v*(Y-b) := by ring
  rw [he]
  refine (abs_add_le ..).trans_lt ?_
  rw [abs_mul, abs_mul]
  have hu := mul_le_mul_of_nonneg_left hx''.le (abs_nonneg u)
  have hv := mul_le_mul_of_nonneg_left hy''.le (abs_nonneg v)
  linarith

theorem spill_mean (r : Rule) (j : Bool) :
    let m := design r
    meanLimit m.law m.ready (scaled m.law m.posting j)
      (expectedLoss m.law () m.signal store geometry j) := by
  let m := design r
  apply conditional_limit
  · exact spill_control m.law m.signal m.ready m.other m.posting store m.debit_net
      geometry m.readiness j
  intro δ hδ
  simp only [Real.norm_eq_abs]
  exact measurement m.law () m.signal m.ready m.other m.posting store
    (centered r) m.no_other m.debit_net geometry m.readiness j hδ

theorem projected_mean (r : Rule) :
    meanLimit (design r).law (design r).ready (projectedShortfall r) (predictedShortfall r) :=
  combine (design r) (spill_mean r true) (spill_mean r false) (weights r).1 (weights r).2

theorem observed_mean (r : Rule) :
    meanLimit (design r).law (design r).ready (observed (design r)) (predictedShortfall r) := by
  let m := design r
  have hm : meanLimit m.law m.ready (centeredMark m.law m.signal revision)
      (-predictedShortfall r) := by
    apply conditional_limit _ _ _ _ (mark_control m.law m.signal m.ready revision)
    intro δ hδ
    simp only [sub_neg_eq_add, ← target_eq r]
    exact marks m.law () m.signal m.ready m.other m.posting store
      (centered r) m.no_other m.debit_net geometry m.readiness revision hδ
  simpa only [one_mul, neg_mul, neg_neg, zero_mul, add_zero, observed, neg_one_mul]
    using combine m hm hm (-1) 0

/-- Both measurements converge to the same value. Its nonvanishing is
equivalent to a positive extra leading cost, including for correlated offers. -/
theorem paired_limit (r : Rule) :
    let m := design r
    meanLimit m.law m.ready (projectedShortfall r) (predictedShortfall r) ∧
    meanLimit m.law m.ready (observed m) (predictedShortfall r) ∧
    meanLimit m.law m.ready (fun B i w => projectedShortfall r B i w - observed m B i w) 0 ∧
    (0 < leadingCost r ↔ predictedShortfall r ≠ 0) := by
  refine ⟨projected_mean r, observed_mean r, ?_, (diagnostic r).2.2⟩
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg, add_neg_cancel] using
    combine (design r) (projected_mean r) (observed_mean r) 1 (-1)

end RenewableSelfRevision.Paired
