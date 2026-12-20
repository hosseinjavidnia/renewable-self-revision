import RenewableSelfRevision.Learning.Attainment
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

open Real Set MeasureTheory Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation

/-- A compulsory waiting interval is traversed before any subsequent call.
The hazard is integrated over that interval. -/
theorem wait_bound {ε H : ℝ} (hε : 0 < ε) (he : ε ≤ 128) (hH : ε/128 ≤ H) :
    exp (-H) ≤ 1 - ε/256 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have hp : (0:ℝ) ≤ 1 - ε/256 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp H) hp)
  nlinarith [mul_le_mul_of_nonneg_left hH hp]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Reaching a further call already requires surviving the preceding
exposure. All sets carry ordinary unconditional probability. -/
theorem reach (A : ℕ → Set Ω) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, μ.real (A (i+1)) ≤ s * μ.real (A i)) (n : ℕ) :
    μ.real (A n) ≤ s^n := by
  induction n with
  | zero =>
    rw [pow_zero, ← measureReal_univ_eq_one (μ := μ)]
    exact measureReal_mono (subset_univ _)
  | succ n ih =>
    rw [pow_succ']
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hs)

/-- Coverage to arbitrary random termination from a fixed per-frame
allowance. Call error may be correlated with the ending state. -/
theorem lifetime (A E : ℕ → Set Ω) (init : Set Ω) {s η b : ℝ}
    (hs : 0 ≤ s) (ht : s < 1) (hb : 0 ≤ b)
    (ha : b ≤ η*(1-s)/4)
    (hi : μ.real init ≤ η/4)
    (h : ∀ i, μ.real (A (i+1)) ≤ s * μ.real (A i))
    (hE : ∀ i, μ.real (E i) ≤ b * μ.real (A i)) :
    μ.real (init ∪ ⋃ i, E i) ≤ η/2 := by
  have he : μ.real (⋃ i, E i) ≤ η/4 := by
    refine Learning.spending E (fun i => b*s^i)
      (fun i => (hE i).trans (mul_le_mul_of_nonneg_left (reach A hs h i) hb)) ?_
    intro n
    rw [← Finset.mul_sum]
    have hn := geom_sum_mul_neg s n
    have hu := mul_le_mul_of_nonneg_left (show 1-s^n ≤ 1 from
      sub_le_self _ (pow_nonneg hs _)) hb
    rw [← hn] at hu
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
    rw [mul_assoc]
    linarith
  exact (measureReal_union_le _ _).trans (by linarith)

omit [IsProbabilityMeasure μ] in
/-- A separate potential guarantee, without exposure discounts, when
the called errors are bounded even at a deterministic horizon. -/
theorem scheduled {r : ℕ} (hr : 0 < r) (E : Fin r → Set Ω) {η b : ℝ}
    (hb : b ≤ η/(8*r)) (h : ∀ i, μ.real (E i) ≤ b) :
    μ.real (⋃ i, E i) ≤ η/8 := by
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [le_div_iff₀ (by positivity)] at hb
  linarith

/-- Pending successful commissioning in the potential frame experiment.
On each frame the matching half costs at most 1% in missed certification,
even allowing the full deduction on the unconditional scale. -/
theorem commissioning (pending : ℕ → Set Ω) (matchMass : ℕ → ℝ)
    (a : ℕ) (ready init support : Set Ω) {η z : ℝ}
    (hmatch : ∀ i, matchMass i = μ.real (pending i)/2)
    (hnext : ∀ i, μ.real (pending (i+1)) ≤
      μ.real (pending i) - matchMass i + 0.01 * μ.real (pending i))
    (hc : univ ⊆ ready ∪ (support ∪ (pending a ∪ init)))
    (hs : μ.real support ≤ z) (hi : μ.real init ≤ η/4) :
    1 - z - 0.51^a - η/4 ≤ μ.real ready := by
  have hr : μ.real (pending a) ≤ 0.51^a :=
    reach pending (by norm_num) (fun i => by linarith [hnext i, hmatch i]) a
  have he := (measureReal_mono (μ := μ) hc).trans (measureReal_union_le _ _)
  rw [measureReal_univ_eq_one] at he
  linarith [measureReal_union_le (μ := μ) support (pending a ∪ init),
    measureReal_union_le (μ := μ) (pending a) init]

theorem enough_frames {η z : ℝ} (hz : z < 0.001) (hη : η < 0.001) :
    ∀ᶠ a : ℕ in atTop, 0.995 < 1 - z - 0.51^a - η/4 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 0.51) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001))] with a ha
  linarith

end RenewableSelfRevision.Formation
