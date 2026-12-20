import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact centering of a finite repeatable block

The indices are admissible block words. The nonnegative masses need not sum to one.
The radius and lower bound in the application come from the Brownian return estimate.
-/

namespace RenewableSelfRevision.Coefficient

open scoped InnerProductSpace

section Tilt
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Unnormalised moment over the allowed finite block words. -/
noncomputable def blockMass (q : ι → ℝ) (H : ι → V) (z : V) : ℝ :=
  ∑ i, q i * Real.exp ⟪z, H i⟫_ℝ

theorem blockMass_continuous (q : ι → ℝ) (H : ι → V) : Continuous (blockMass q H) := by
  unfold blockMass
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.inner continuous_const))

theorem blockMass_derivative (q : ι → ℝ) (H : ι → V) (z v : V) :
    HasDerivAt (fun t : ℝ => blockMass q H (z + t • v))
      ⟪v, ∑ i, (q i * Real.exp ⟪z, H i⟫_ℝ) • H i⟫_ℝ 0 := by
  rw [inner_sum]
  unfold blockMass
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const ⟪v, H i⟫_ℝ).const_add
    ⟪z, H i⟫_ℝ).exp.const_mul (q i)
  simpa only [real_inner_smul_right, inner_add_left, real_inner_smul_left, zero_mul,
    add_zero, one_mul, mul_assoc] using hd

/-- An interior minimum of the unnormalised mass gives exactly zero vector mean. -/
theorem zero_weighted_mark_of_local_min (q : ι → ℝ) (H : ι → V) (z : V)
    (hz : IsLocalMin (blockMass q H) z) :
    ∑ i, (q i * Real.exp ⟪z, H i⟫_ℝ) • H i = 0 := by
  let v := ∑ i, (q i * Real.exp ⟪z, H i⟫_ℝ) • H i
  let g (t : ℝ) := z + t • v
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hz' : IsLocalMin (blockMass q H) (g 0) := by simpa [g] using hz
  have hm := hz'.comp_continuous (hg.continuousAt (x := 0))
  exact (inner_self_eq_zero (𝕜 := ℝ) (x := v)).mp
    (hm.hasDerivAt_eq_zero (blockMass_derivative q H z v))

variable [FiniteDimensional ℝ V]

/-- A lower mass bound on a closed ball, and boundary mass strictly above the central
mass, give a bounded price and an exactly centered probability distribution. -/
theorem centered_block_law (q : ι → ℝ) (H : ι → V) (hq : ∀ i, 0 ≤ q i)
    {R m : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hlower : ∀ z, ‖z‖ ≤ R → m ≤ blockMass q H z)
    (hsphere : ∀ z, ‖z‖ = R → blockMass q H 0 < blockMass q H z) :
    ∃ (z : V) (p : ι → ℝ), ‖z‖ < R ∧ m ≤ blockMass q H z ∧
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∑ i, p i • H i) = 0 ∧
      ∀ i, p i * blockMass q H z = q i * Real.exp ⟪z, H i⟫_ℝ := by
  have h0 : (0 : V) ∈ Metric.closedBall (0 : V) R := Metric.mem_closedBall_self hR.le
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : V) R).exists_isMinOn
    ⟨0, h0⟩ (blockMass_continuous q H).continuousOn
  have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
  have hlt : ‖z‖ < R := lt_of_le_of_ne hle fun he => (hsphere z he).not_ge (hmin h0)
  have hz' : z ∈ Metric.ball (0 : V) R := by simpa [Metric.mem_ball] using hlt
  have hloc := hmin.isLocalMin (Metric.closedBall_mem_nhds_of_mem hz')
  have he := zero_weighted_mark_of_local_min q H z hloc
  let B := blockMass q H z
  have hB : 0 < B := hm.trans_le (hlower z hle)
  let p (i : ι) := B⁻¹ * (q i * Real.exp ⟪z, H i⟫_ℝ)
  refine ⟨z, p, hlt, hlower z hle, fun i => ?_, ?_, ?_, fun i => ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hB.le) (mul_nonneg (hq i) (Real.exp_pos _).le)
  · unfold p
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hB.ne'
  · unfold p
    simp_rw [mul_smul B⁻¹]
    rw [← Finset.smul_sum, he, smul_zero]
  · change (B⁻¹ * (q i * Real.exp ⟪z, H i⟫_ℝ)) * B = _
    rw [mul_comm _ B, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]

end Tilt


section Likelihood

variable {κ Ω : Type*} [Fintype κ]

/-- Along one concatenation, normalizers and prices may depend on all earlier blocks.
The pointwise density identity and the realized price sum suffice. -/
theorem path_likelihood_lower (p q B t : κ → ℝ) {m A : ℝ} (hm : 0 ≤ m)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hB : ∀ j, m ≤ B j)
    (hcost : ∑ j, t j ≤ A) (hid : ∀ j, p j * B j = q j * Real.exp (t j)) :
    (∏ j, p j) * m ^ Fintype.card κ * Real.exp (-A) ≤ ∏ j, q j := by
  have he : (∏ j, p j) * (∏ j, B j) = (∏ j, q j) * Real.exp (∑ j, t j) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hid j
  have hn : m ^ Fintype.card κ ≤ ∏ j, B j := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : κ => m)
      (g := B) (fun _ _ => hm) (fun j _ => hB j)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos A)]
  exact (mul_le_mul_of_nonneg_left hn (Finset.prod_nonneg fun j _ => hp j)).trans
    (he.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost)
      (Finset.prod_nonneg fun j _ => hq j)))

/-- Unnormalised lower mass on an arbitrary chosen event of whole-block histories. -/
theorem event_likelihood_lower (E : Finset Ω) (p q B t : Ω → κ → ℝ)
    {m A : ℝ} (hm : 0 ≤ m) (hp : ∀ ω ∈ E, ∀ j, 0 ≤ p ω j)
    (hq : ∀ ω ∈ E, ∀ j, 0 ≤ q ω j) (hB : ∀ ω ∈ E, ∀ j, m ≤ B ω j)
    (hcost : ∀ ω ∈ E, ∑ j, t ω j ≤ A)
    (hid : ∀ ω ∈ E, ∀ j, p ω j * B ω j = q ω j * Real.exp (t ω j)) :
    (∑ ω ∈ E, ∏ j, p ω j) * m ^ Fintype.card κ * Real.exp (-A) ≤
      ∑ ω ∈ E, ∏ j, q ω j := by
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun ω hω => path_likelihood_lower _ _ _ _ hm (hp ω hω)
    (hq ω hω) (hB ω hω) (hcost ω hω) (hid ω hω)

end Likelihood


section Repetition

variable {S ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A state records the position and mode at the start of a repeatable block.
Each action is one admissible full block word. Forbidden actions may have zero mass.
The original unnormalised row is q. The auxiliary centered probability row is p. -/
structure CenteredControl (step : S → ι → S) (q : S → ι → ℝ) (H : S → ι → V)
    (m C : ℝ) where
  p : S → ι → ℝ
  price : S → V
  q_nonneg : ∀ s i, 0 ≤ q s i
  p_nonneg : ∀ s i, 0 ≤ p s i
  p_total : ∀ s, ∑ i, p s i = 1
  centered : ∀ s, ∑ i, p s i • H s i = 0
  energy : ∀ s, ∑ i, p s i * (‖H s i‖ ^ 2 + ⟪price s, H s i⟫_ℝ ^ 2) ≤ C
  density : ∀ s i, p s i * m ≤ q s i * Real.exp ⟪price s, H s i⟫_ℝ

/-- Original mass after k full blocks, restricted only by the terminal mark window.
The transition function permits arbitrary dependence on the state at each join. -/
noncomputable def windowMass (step : S → ι → S) (q : S → ι → ℝ) (H : S → ι → V)
    (L : ℝ) : ℕ → S → V → ℝ
  | 0, _, x => if ‖x‖ ≤ L then 1 else 0
  | k + 1, s, x => ∑ i, q s i * windowMass step q H L k (step s i) (x + H s i)

namespace CenteredControl

variable {step : S → ι → S} {q : S → ι → ℝ} {H : S → ι → V} {m C : ℝ}

theorem window_nonneg (D : CenteredControl step q H m C) (L : ℝ) (k : ℕ) (s : S) (x : V) :
    0 ≤ windowMass step q H L k s x := by
  induction k generalizing s x with
  | zero => simp only [windowMass]; split <;> norm_num
  | succ k ih =>
    rw [windowMass]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (D.q_nonneg s i) (ih _ _)

theorem weighted_inner_zero (D : CenteredControl step q H m C) (s : S) (v : V) :
    ∑ i, D.p s i * ⟪v, H s i⟫_ℝ = 0 := by
  simp_rw [← real_inner_smul_right]
  rw [← inner_sum, D.centered, inner_zero_right]

/-- One step consumes at most C units of expected squared mark and price error. -/
theorem one_step_budget (D : CenteredControl step q H m C) (s : S) (x : V) (a b : ℝ) :
    b - ‖x‖ ^ 2 - a ^ 2 - C ≤
      ∑ i, D.p s i * (b - ‖x + H s i‖ ^ 2 - (a + ⟪D.price s, H s i⟫_ℝ) ^ 2) := by
  calc
    _ ≤ (b - ‖x‖ ^ 2 - a ^ 2) * (∑ i, D.p s i) -
          2 * (∑ i, D.p s i * ⟪x, H s i⟫_ℝ) -
          (2 * a) * (∑ i, D.p s i * ⟪D.price s, H s i⟫_ℝ) -
          ∑ i, D.p s i * (‖H s i‖ ^ 2 + ⟪D.price s, H s i⟫_ℝ ^ 2) := by
            rw [D.p_total, D.weighted_inner_zero, D.weighted_inner_zero]
            linarith [D.energy s]
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_add_sq_real]
      ring


/-- Finite-horizon change of measure with a quadratic error budget.
This direct inequality avoids taking a strong-law limit under an infinite path law. -/
theorem window_budget (D : CenteredControl step q H m C) (hm : 0 ≤ m)
    {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (s : S) (x : V) (a : ℝ) :
    m ^ k * Real.exp (a - L) * (L ^ 2 - k * C - ‖x‖ ^ 2 - a ^ 2) ≤
      windowMass step q H L k s x * L ^ 2 := by
  induction k generalizing s x a with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero, windowMass]
    by_cases h : 0 ≤ L ^ 2 - ‖x‖ ^ 2 - a ^ 2
    · have hx : ‖x‖ ≤ L := by nlinarith
      rw [if_pos hx, one_mul]
      have ha : a ≤ L := by nlinarith [norm_nonneg x]
      exact (mul_le_of_le_one_left h (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ha))).trans
        (by nlinarith)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (le_of_not_ge h)).trans
        (mul_nonneg (by split <;> norm_num) (sq_nonneg _))
  | succ k ih =>
    let t (i : ι) := ⟪D.price s, H s i⟫_ℝ
    let B (i : ι) := L ^ 2 - k * C - ‖x + H s i‖ ^ 2 - (a + t i) ^ 2
    have hbudget :
        L ^ 2 - ((k + 1 : ℕ) : ℝ) * C - ‖x‖ ^ 2 - a ^ 2 ≤ ∑ i, D.p s i * B i := by
      refine le_trans ?_ (D.one_step_budget s x a (L ^ 2 - k * C))
      rw [Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    rw [windowMass, Finset.sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hbudget
      (mul_nonneg (pow_nonneg hm (k + 1)) (Real.exp_nonneg (a - L)))) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hden : D.p s i * m * Real.exp (-t i) ≤ q s i := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact D.density s i
    have hnn := mul_nonneg (mul_nonneg (D.p_nonneg s i) hm) (Real.exp_nonneg (-t i))
    have hchild := ih (step s i) (x + H s i) (a + t i)
    calc
      _ = D.p s i * m * Real.exp (-t i) *
          (m ^ k * Real.exp (a + t i - L) * B i) := by
            rw [show a - L = -t i + (a + t i - L) by ring, Real.exp_add, pow_succ]
            ring
      _ ≤ D.p s i * m * Real.exp (-t i) *
          (windowMass step q H L k (step s i) (x + H s i) * L ^ 2) :=
            mul_le_mul_of_nonneg_left hchild hnn
      _ ≤ _ := by
        rw [mul_assoc (q s i)]
        exact mul_le_mul_of_nonneg_right hden
          (mul_nonneg (D.window_nonneg _ _ _ _) (sq_nonneg _))


/-- Explicit lower bound at a fixed horizon. The rate penalty per block is L/k. -/
theorem window_lower (D : CenteredControl step q H m C) (hm : 0 ≤ m)
    {L : ℝ} (hL : 0 < L) (k : ℕ) (s : S) (hk : 2 * k * C ≤ L ^ 2) :
    m ^ k * Real.exp (-L) / 2 ≤ windowMass step q H L k s 0 := by
  have hb := D.window_budget hm hL.le k s 0 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, zero_sub] at hb
  apply le_of_mul_le_mul_right _ (pow_pos hL 2)
  refine le_trans ?_ hb
  rw [show m ^ k * Real.exp (-L) / 2 * L ^ 2 =
    m ^ k * Real.exp (-L) * (L ^ 2 / 2) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (pow_nonneg hm k) (Real.exp_nonneg _))

/-- Each fixed positive tolerance per block has the claimed exponential lower bound
for all sufficiently large block counts, without constructing an infinite trajectory. -/
theorem eventually_window_lower (D : CenteredControl step q H m C) (hm : 0 ≤ m)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s,
      (m * Real.exp (-η)) ^ k / 2 ≤ windowMass step q H (k * η) k s 0 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / η ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (K + 1)] with k hk s
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk' : 2 * C / η ^ 2 < (k : ℝ) :=
    hK.trans (by exact_mod_cast (show K < k by omega))
  have hbound : 2 * (k : ℝ) * C ≤ ((k : ℝ) * η) ^ 2 := by
    have hu := mul_le_mul_of_nonneg_left ((div_lt_iff₀ (pow_pos hη 2)).mp hk').le hkpos.le
    nlinarith only [hu]
  rw [mul_pow, ← Real.exp_nat_mul, mul_neg]
  exact D.window_lower hm (mul_pos hkpos hη) k s hbound


variable [FiniteDimensional ℝ V]

/-- Rowwise minimization gives a single control with a uniform second-moment bound.
No finiteness of the set of starts is assumed. -/
theorem of_mass_bounds (step : S → ι → S) (q : S → ι → ℝ) (H : S → ι → V)
    (hq : ∀ s i, 0 ≤ q s i) {K R m : ℝ} (hK : ∀ s i, ‖H s i‖ ≤ K)
    (hR : 0 < R) (hm : 0 < m)
    (hlower : ∀ s z, ‖z‖ ≤ R → m ≤ blockMass (q s) (H s) z)
    (hsphere : ∀ s z, ‖z‖ = R → blockMass (q s) (H s) 0 < blockMass (q s) (H s) z) :
    Nonempty (CenteredControl step q H m (K ^ 2 + (R * K) ^ 2)) := by
  choose z p hz hmass hp htotal hcent hid using fun s =>
    centered_block_law (q s) (H s) (hq s) hR hm (hlower s) (hsphere s)
  refine ⟨⟨p, z, hq, hp, htotal, hcent, fun s => ?_, fun s i => ?_⟩⟩
  · have hbound (i : ι) : ‖H s i‖ ^ 2 + ⟪z s, H s i⟫_ℝ ^ 2 ≤ K ^ 2 + (R * K) ^ 2 := by
      have ha : |⟪z s, H s i⟫_ℝ| ≤ R * K :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hz s).le (hK s i) (norm_nonneg _) hR.le)
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hK s i) 2)
        (by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2)
    calc
      _ ≤ ∑ i, p s i * (K ^ 2 + (R * K) ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hp s i)
      _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]
  · exact (mul_le_mul_of_nonneg_left (hmass s) (hp s i)).trans_eq (hid s i)

/-- Direct bridge from the finite moment inequalities to the many-block lower bound.
This applies separately at each fixed capacity, horizon and choice of price radius. -/
theorem repeated_blocks_lower (step : S → ι → S) (q : S → ι → ℝ) (H : S → ι → V)
    (hq : ∀ s i, 0 ≤ q s i) {K R m η : ℝ} (hK : ∀ s i, ‖H s i‖ ≤ K)
    (hR : 0 < R) (hm : 0 < m) (hη : 0 < η)
    (hlower : ∀ s z, ‖z‖ ≤ R → m ≤ blockMass (q s) (H s) z)
    (hsphere : ∀ s z, ‖z‖ = R → blockMass (q s) (H s) 0 < blockMass (q s) (H s) z) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s,
      (m * Real.exp (-η)) ^ k / 2 ≤ windowMass step q H (k * η) k s 0 := by
  obtain ⟨D⟩ := of_mass_bounds step q H hq hK hR hm hlower hsphere
  exact D.eventually_window_lower hm.le hη

end CenteredControl

end Repetition

end RenewableSelfRevision.Coefficient
