import RenewableSelfRevision.Nonlinear.Compare

/-! Proportional leakage and monotone exchange. The diagonal is included
in the finite sum because oddness makes its value zero. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real Finset
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {K : ℝ≥0}
  {ℓ : κ → ℝ} {k : κ → κ → ℝ} {φ : ℝ → ℝ}

def exchange (ℓ : κ → ℝ) (k : κ → κ → ℝ) (φ : ℝ → ℝ) (x : κ → ℝ) (i : κ) :=
  ℓ i * (1-x i) + ∑ j, k i j * φ (x j-x i)

theorem exchange_order (ℓ : κ → ℝ) (hk : ∀ i j, 0 ≤ k i j) (hm : Monotone φ) :
    Cooperative (exchange ℓ k φ) := by
  intro x y _ hxy i hi
  rw [exchange,exchange,hi]
  exact add_le_add le_rfl (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hm (by linarith [hxy j])) (hk i j))

theorem exchange_shift (hℓ : ∀ i, 0 ≤ ℓ i) (k : κ → κ → ℝ) (φ : ℝ → ℝ) :
    Shift (exchange ℓ k φ) := by
  intro x _ c hc i
  simp only [exchange,add_sub_add_right_eq_sub]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (hℓ i)) le_rfl

theorem exchange_lipschitz (hℓ : ∀ i, 0 ≤ ℓ i) (hk : ∀ i j, 0 ≤ k i j)
    (hp : LipschitzWith K φ) :
    ∃ C, LipschitzWith C (exchange ℓ k φ) := by
  let c (i : κ) : ℝ := ℓ i + ∑ j, 2*k i j*K
  have hc (i : κ) : 0 ≤ c i :=
    add_nonneg (hℓ i) (sum_nonneg fun j _ => mul_nonneg (mul_nonneg two_pos.le (hk i j)) K.coe_nonneg)
  refine ⟨⟨∑ i, c i,sum_nonneg fun _ _ => hc _⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  refine le_trans (b:=c i * dist x y) ?_ (mul_le_mul_of_nonneg_right
    (single_le_sum (f:=c) (fun _ _ => hc _) (mem_univ i)) dist_nonneg)
  rw [exchange,exchange]
  refine (dist_add_add_le ..).trans ?_
  unfold c
  rw [add_mul,sum_mul]
  refine add_le_add ?_ ?_
  · rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (hℓ i),sub_sub_sub_cancel_left,
      ← Real.dist_eq,dist_comm]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist ..) (hℓ i)
  · rw [Real.dist_eq,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (hk i j),← Real.dist_eq]
    have he := (dist_sub_sub_le (x j) (x i) (y j) (y i)).trans
      (add_le_add (dist_le_pi_dist ..) (dist_le_pi_dist ..))
    refine (mul_le_mul_of_nonneg_left ((hp.dist_le_mul ..).trans
      (mul_le_mul_of_nonneg_left he K.coe_nonneg)) (hk i j)).trans_eq ?_
    ring

theorem exchange_flow (hℓ : ∀ i, 0 ≤ ℓ i) (hk : ∀ i j, 0 ≤ k i j)
    (hp : LipschitzWith K φ) (hm : Monotone φ) :
    Ordered (exchange ℓ k φ) ∧ Nonexpansive (exchange ℓ k φ) := by
  obtain ⟨_,hb⟩ := exchange_lipschitz hℓ hk hp
  have ho := exchange_order ℓ hk hm
  exact ⟨ordered hb ho,nonexpansive hb ho (exchange_shift hℓ k φ)⟩

theorem exchange_equal (ℓ : κ → ℝ) (k : κ → κ → ℝ) (hp : ∀ a, φ (-a) = -φ a)
    (x : ℝ) (i : κ) : exchange ℓ k φ (fun _ => x) i = ℓ i*(1-x) := by
  have h := hp 0
  rw [neg_zero] at h
  simp [exchange,show φ 0 = 0 by linarith]

theorem exchange_total (ℓ : κ → ℝ) (hk : ∀ i j, k i j = k j i)
    (hp : ∀ a, φ (-a) = -φ a) (x : κ → ℝ) :
    ∑ i, exchange ℓ k φ x i = ∑ i, ℓ i * (1-x i) := by
  let f (i j : κ) := k i j * φ (x j - x i)
  have he : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    unfold f
    rw [hk i j,← neg_sub (x i) (x j),hp,mul_neg]
  simp only [exchange,sum_add_distrib]
  exact add_eq_left.mpr (show ∑ i, ∑ j, f i j = 0 by linarith)

end RenewableSelfRevision.Nonlinear
