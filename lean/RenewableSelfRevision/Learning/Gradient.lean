import RenewableSelfRevision.Learning.Damage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

open Set Topology Filter

noncomputable section

namespace RenewableSelfRevision.Learning

variable {I : Type*} [Fintype I]

/-- One coordinate of the frozen-weight gradient. -/
def gradient (w J : I → ℝ) := -∑ i, w i * J i

theorem frozen_gradient (w : I → ℝ) (f : I → ℝ → ℝ) (J : I → ℝ)
    (hf : ∀ i, HasDerivAt (f i) (J i) 0) :
    HasDerivAt (fun h => gradient w (fun i => f i h)) (gradient w J) 0 := by
  unfold gradient
  apply HasDerivAt.neg
  exact HasDerivAt.fun_sum fun i _ => (hf i).const_mul _

theorem affine_gradient (w m J : I → ℝ) :
    HasDerivAt (fun h => gradient w (fun i => m i + h * J i)) (gradient w J) 0 := by
  refine frozen_gradient w (fun i h => m i + h * J i) _ fun i => ?_
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (J i)).const_add (m i)

theorem weighted_error (w J K δ : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ i, |K i - J i| ≤ δ i) :
    |gradient w K - gradient w J| ≤ ∑ i, w i * δ i := by
  unfold gradient
  rw [neg_sub_neg, abs_sub_comm, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (he i) (hw i)

theorem gradient_sign_iff (w J : I → ℝ) (σ : ℝ) :
    0 < σ * gradient w J ↔ σ * (∑ i, w i * J i) < 0 := by
  rw [gradient, mul_neg, neg_pos]

theorem stored_sign {a b e : ℝ} (he : |b-a| ≤ e) (h : e < |a|) :
    (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  rw [abs_le] at he
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha] at h
    exact Or.inl ⟨by linarith, by linarith⟩
  rw [abs_of_nonpos ha] at h
  exact Or.inr ⟨by linarith, by linarith⟩

def weights (u : ℝ) (q : I → ℝ) (i : I) := u * q i / ∑ j, q j

theorem weighted_value (u : ℝ) (q J : I → ℝ) :
    gradient (weights u q) J = (u / ∑ j, q j) * gradient q J := by
  unfold gradient weights
  rw [mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem normalized_sign {q J : I → ℝ} {u σ : ℝ} (hu : 0 < u)
    (hq : ∀ i, 0 ≤ q i) : 0 < σ * gradient (weights u q) J ↔ 0 < σ * gradient q J := by
  rw [weighted_value, mul_left_comm]
  by_cases hs : 0 < ∑ j, q j
  · exact mul_pos_iff_of_pos_left (div_pos hu hs)
  have he : ∑ j, q j = 0 := le_antisymm (le_of_not_gt hs) (Finset.sum_nonneg fun i _ => hq i)
  have hz : ∀ i, q i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq j)).mp he i (Finset.mem_univ _)
  simp [gradient, hz]

def shortfall (v lower : I → ℝ) (i : I) := max 0 (v i - lower i)

omit [Fintype I] in
theorem shortfall_nonneg (v lower : I → ℝ) (i : I) : 0 ≤ shortfall v lower i :=
  le_max_left _ _

theorem taylor_shortfall {v a : ℝ} {B L : ℝ → ℝ}
    (hb : Tendsto (fun t => (v-B t)/t) (𝓝[>] 0) (𝓝 a))
    (hl : Tendsto (fun t => (B t-L t)/t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => max 0 (v-L t) / t) (𝓝[>] 0) (𝓝 (max 0 a)) := by
  have hh : Tendsto (fun t => (v-L t)/t) (𝓝[>] 0) (𝓝 a) := by
    simpa only [← add_div, sub_add_sub_cancel, add_zero] using hb.add hl
  refine (tendsto_const_nhds.max hh).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp := (show 0 < t from ht).le
  rcases le_total 0 (v - L t) with h | h
  · rw [max_eq_right h, max_eq_right (div_nonneg h hp)]
  · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hp), zero_div]

theorem square_width {B L : ℝ → ℝ}
    (hw : ∀ᶠ t in 𝓝[>] 0, L t ≤ B t ∧ B t - L t ≤ t^2) :
    Tendsto (fun t => (B t - L t)/t) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  · filter_upwards [hw, self_mem_nhdsWithin] with t h ht
    exact div_nonneg (sub_nonneg.mpr h.1) (show (0:ℝ) ≤ t from le_of_lt ht)
  · filter_upwards [hw, self_mem_nhdsWithin] with t h ht
    change (B t - L t)/t ≤ t
    rw [div_le_iff₀ (show 0 < t from ht)]
    simpa [sq] using h.2



theorem gradient_limit {q J : I → ℝ → ℝ} {a b : I → ℝ}
    (hq : ∀ i, Tendsto (fun t => q i t/t) (𝓝[>] 0) (𝓝 (a i)))
    (hJ : ∀ i, Tendsto (fun t => J i t/t) (𝓝[>] 0) (𝓝 (b i))) :
    Tendsto (fun t => gradient (fun i => q i t) (fun i => J i t) / t^2)
      (𝓝[>] 0) (𝓝 (gradient a b)) := by
  have hh := (tendsto_finset_sum Finset.univ fun i _ => (hq i).mul (hJ i)).neg
  apply hh.congr'
  refine Eventually.of_forall fun t => ?_
  dsimp only [gradient]
  rw [div_eq_mul_inv, neg_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gradient_base_limit {q b : I → ℝ} {J : I → ℝ → ℝ}
    (hJ : ∀ i, Tendsto (fun t => J i t/t) (𝓝[>] 0) (𝓝 (b i))) :
    Tendsto (fun t => gradient q (fun i => J i t) / t) (𝓝[>] 0) (𝓝 (gradient q b)) := by
  have hh := (tendsto_finset_sum Finset.univ fun i _ => (hJ i).const_mul (q i)).neg
  apply hh.congr'
  refine Eventually.of_forall fun t => ?_
  dsimp only [gradient]
  rw [div_eq_mul_inv, neg_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

def leadingGradient (p : Rates) (α β : ℝ) :=
  gradient (fun i => max 0 (decline p i)) (sensitivity p α β)

def active (p : Rates) (L : Fin 4 → ℝ → ℝ) (t : ℝ) :=
  shortfall (start p) (fun i => L i t)

theorem measured_limit {p : Rates} {α β : ℝ} {L B J : Fin 4 → ℝ → ℝ}
    (hr : leadingRows p α β B J)
    (hL : ∀ i, Tendsto (fun t => (B i t - L i t)/t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => gradient (active p L t) (fun i => J i t)/t^2)
      (𝓝[>] 0) (𝓝 (leadingGradient p α β)) :=
  gradient_limit (q := fun i t => max 0 (start p i - L i t))
    (fun i => taylor_shortfall (hr i).1 (hL i)) (fun i => (hr i).2)

/-- Positive actual risk suffices. The factor may vary at every inspection. -/
theorem measured_sign {p : Rates} {α β σ : ℝ} {L B J : Fin 4 → ℝ → ℝ}
    (hr : leadingRows p α β B J)
    (hL : ∀ i, Tendsto (fun t => (B i t - L i t)/t) (𝓝[>] 0) (𝓝 0))
    (hs : 0 < σ * leadingGradient p α β) :
    ∀ᶠ t in 𝓝[>] 0, ∀ u > (0:ℝ),
      0 < σ * gradient (weights u (active p L t)) (fun i => J i t) := by
  have hh := ((measured_limit hr hL).const_mul σ).eventually (lt_mem_nhds hs)
  filter_upwards [hh, self_mem_nhdsWithin] with t ht ht'
  intro u hu
  apply (normalized_sign (q := active p L t) hu (shortfall_nonneg _ _)).mpr
  rw [← mul_div_assoc] at ht
  simpa only [zero_mul] using (lt_div_iff₀ (sq_pos_of_pos (show 0 < t from ht'))).mp ht

theorem stored_rows {p : Rates} {α β : ℝ} {B J K : Fin 4 → ℝ → ℝ}
    (hr : leadingRows p α β B J)
    (hK : ∀ i, Tendsto (fun t => (K i t - J i t)/t) (𝓝[>] 0) (𝓝 0)) :
    leadingRows p α β B K := by
  intro i
  exact ⟨(hr i).1, by simpa only [← add_div, sub_add_cancel, zero_add]
    using ((hK i).add (hr i).2)⟩

theorem measured_first_coefficient (p : Rates) (q : Fin 4 → ℝ) :
    gradient q (sensitivity p 1 0) =
      q 0 * p.b1 / (p.W+2) - q 2 / 2 := by
  simp [gradient, Fin.sum_univ_succ, sensitivity]
  ring

theorem measured_second_coefficient (p : Rates) (q : Fin 4 → ℝ) (β : ℝ) :
    gradient q (sensitivity p 0 β) =
      β * (q 0 * p.b2 / (p.W+2) - q 3 / 2) := by
  simp [gradient, Fin.sum_univ_succ, sensitivity]
  ring

end RenewableSelfRevision.Learning



