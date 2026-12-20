import RenewableSelfRevision.Leak.Stroke

/-! A pair of successive deficits has an exact positive slack lower
bound at fixed large capacity. Splitting this slack equally across the
two endpoints gives a telescoping affine potential. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Markov RobinPass Filter Topology
open scoped Classical
variable {ℓ a B x δ : ℝ} {w : List Bool} {u : Bool}

structure Large (ℓ a B : ℝ) : Prop where
  pos : 0 < B
  one : 1 ≤ B
  loss : 2*ℓ ≤ B
  width : 1/(2*B) ≤ a

theorem large (ℓ : ℝ) (ha : 0 < a) : ∀ᶠ B in atTop, Large ℓ a B := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2*ℓ),eventually_ge_atTop (1/a)] with B hp h1 hl hw
  refine ⟨hp,h1,hl,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [(div_le_iff₀ ha).mp hw]

include u in
theorem pair_slack (hB : Large ℓ a B) (hl : 0 ≤ ℓ) (ha : a ≤ 1) (hx : 0 ≤ x)
    (hx' : x ≤ a) (hy : stroke ℓ B x u ≤ a) :
    1/(2*B) ≤ (a-x)+(a-stroke ℓ B x u) := by
  have hp := hB.pos
  have h1 : 0 ≤ 1/(2*B) := by positivity
  have h2 : ℓ*(1-x)/B^2 ≤ 1/(2*B) := by
    field_simp
    nlinarith [hB.loss]
  have h3 : 1/B = 2*(1/(2*B)) := by field_simp
  have h4 : 0 ≤ ℓ*(1-x)/B^2 := by
    have := sub_nonneg.mpr (hx'.trans ha)
    positivity
  cases u
  · have hh : stroke ℓ B x false ≤ a-1/(2*B) := by
      refine max_le (sub_nonneg.mpr hB.width) ?_
      rw [Y,if_neg (by decide : ¬ false = true),neg_div]
      linarith
    linarith
  · have hh := (le_max_right _ _).trans hy
    rw [Y,if_pos rfl] at hh
    linarith

def factor (ℓ B : ℝ) := B-ℓ/(2*B)
def endpoint (ℓ a B : ℝ) := ℓ*(1-a)+ℓ/(4*B)

theorem factor_nonneg (hB : Large ℓ a B) : 0 ≤ factor ℓ B := by
  have hp := hB.pos
  rw [factor,sub_nonneg,div_le_iff₀ (by positivity)]
  nlinarith [hB.one,hB.loss]

theorem stroke_gap (hB : Large ℓ a B) (hl : 0 ≤ ℓ) (ha : a ≤ 1) (hx : 0 ≤ x)
    (hx' : x ≤ a) (hy : stroke ℓ B x u ≤ a) :
    Y () u + endpoint ℓ a B / B ≤ factor ℓ B * (stroke ℓ B x u - x) := by
  have hp := hB.pos
  have hh : x + Y () u/B + ℓ*(1-x)/B^2 ≤ stroke ℓ B x u := le_max_right _ _
  have hs := pair_slack hB hl ha hx hx' hy
  have hu := mul_le_mul_of_nonneg_left hs hl
  unfold endpoint factor
  field_simp at hh hu ⊢
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

theorem word_gap (hB : Large ℓ a B) (hl : 0 ≤ ℓ) (ha : a ≤ 1) (hx : 0 ≤ x)
    (h : Safe ℓ a B x w) :
    Q.accumulated Y () w + w.length*(endpoint ℓ a B/B) ≤ factor ℓ B*(a-x) := by
  induction w generalizing x with
  | nil =>
    simp only [Law.accumulated,List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg (factor_nonneg hB) (sub_nonneg.mpr h.start)
  | cons u v ih =>
    have he := stroke_gap hB hl ha hx h.start h.2.start
    have hh := ih stroke_nn h.2
    rw [Law.accumulated,List.length_cons,Nat.cast_add,Nat.cast_one]
    change Y () u + Q.accumulated Y () v + _ ≤ _
    linarith

theorem no_word (hB : Large ℓ a B) (hl : 0 ≤ ℓ) (ha : a ≤ 1)
    (hd : δ < endpoint ℓ a B) :
    ∀ᶠ n : ℕ in atTop, ∀ w, w.length = n → ¬ test ℓ a B δ () w := by
  have hp := hB.pos
  have he : 0 < (endpoint ℓ a B - δ)/B := div_pos (sub_pos.mpr hd) hp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (factor ℓ B*(a-0)/((endpoint ℓ a B - δ)/B)))] with n hn v hv h
  have hu := word_gap hB hl ha le_rfl h.1
  have hm := h.2
  rw [hv] at hu hm
  have hh := (div_lt_iff₀ he).mp hn
  field_simp at hh hm hu
  linarith

theorem threshold_excluded (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ B in atTop, ∀ δ ≤ ℓ*(1-a), gammaSup ℓ a B δ = ⊥ ∧ gammaInf ℓ a B δ = ⊥ := by
  filter_upwards [large ℓ ha] with B hB δ hd
  have hp := hB.pos
  have he : δ < endpoint ℓ a B := hd.trans_lt (lt_add_of_pos_right _ (by positivity))
  exact excluded Q.weightPath (test ℓ a) () B δ (no_word hB hl.le ha' he)

end RenewableSelfRevision.Leak
