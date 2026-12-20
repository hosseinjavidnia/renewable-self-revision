import RenewableSelfRevision.Perron.Mass

/-! Conversion from uniform finite-horizon estimates to the loss exponent. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Filter Finset Real Markov Markov.Law
open scoped Topology Classical

theorem factor_bounds {C D r s : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    {u : ℕ → ℝ} (h : ∀ n : ℕ, C * r^n ≤ u n ∧ u n ≤ D * s^n) :
    r ≤ factor u ∧ factor u ≤ s := by
  have hn (n : ℕ) : 0 ≤ u n := (mul_nonneg hC.le (pow_nonneg hr n)).trans (h n).1
  refine ⟨?_,factor_le hD hs hn fun n => (h n).2⟩
  have hi : (fun n : ℕ => (C * r^n) ^ (1/(n:ℝ))) ≤ᶠ[atTop]
      (fun n : ℕ => u n ^ (1/(n:ℝ))) :=
    Eventually.of_forall fun n => Real.rpow_le_rpow (mul_nonneg hC.le (pow_nonneg hr n)) (h n).1
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hu : (fun n : ℕ => u n ^ (1/(n:ℝ))) ≤ᶠ[atTop]
      (fun n : ℕ => (D * s^n) ^ (1/(n:ℝ))) :=
    Eventually.of_forall fun n => Real.rpow_le_rpow (hn n) (h n).2
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hl := root_geometric hC hr
  have hb := (root_geometric hD hs).isBoundedUnder_le.mono_le hu
  exact hl.limsup_eq.symm.le.trans (limsup_le_limsup hi
    hl.isBoundedUnder_ge.isCoboundedUnder_le hb)

/-- For zero factors the logarithmic convention is separate. This lemma
establishes strict positivity before evaluating the real-valued logarithm. -/
theorem loss_bounds {R C D a b : ℝ} (hR : 0 < R) (hC : 0 < C) (hD : 0 < D)
    {u : ℕ → ℝ} (h : ∀ n : ℕ,
      C * exp (-a*n) ≤ u n / R^n ∧ u n / R^n ≤ D * exp (-b*n)) :
    0 < factor u ∧ b ≤ log (R / factor u) ∧ log (R / factor u) ≤ a := by
  have hh (n : ℕ) : C * (exp (-a) * R)^n ≤ u n ∧ u n ≤ D * (exp (-b) * R)^n := by
    have hu := h n
    rw [le_div_iff₀ (pow_pos hR n),div_le_iff₀ (pow_pos hR n),
      mul_comm (-a),mul_comm (-b),exp_nat_mul,exp_nat_mul,mul_assoc,mul_assoc] at hu
    rwa [mul_pow,mul_pow]
  obtain ⟨hlo,hhi⟩ := factor_bounds hC hD (mul_pos (exp_pos _) hR).le
    (mul_pos (exp_pos _) hR).le hh
  have hp := (mul_pos (exp_pos _) hR).trans_le hlo
  refine ⟨hp,?_,?_⟩
  · rw [← exp_le_exp, exp_log (div_pos hR hp),le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left hhi (exp_pos b).le).trans_eq
      (by rw [← mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul])
  · rw [← exp_le_exp, exp_log (div_pos hR hp),div_le_iff₀ hp]
    exact le_trans (le_of_eq
      (show R = exp a * (exp (-a) * R) by
        rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]))
      (mul_le_mul_of_nonneg_left hlo (exp_pos a).le)

theorem log_limit {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (h : ∀ δ : ℝ, 0 < δ → δ < α → ∀ᶠ B in atTop,
      exp (-(α+δ)*B) ≤ f B ∧ f B ≤ exp (-(α-δ)*B)) :
    Tendsto (fun B => log (f B) / B) atTop (𝓝 (-α)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min hα (show 0 < -α-a by linarith))
    filter_upwards [h δ hd (lt_min_iff.mp hδ).1,eventually_gt_atTop (0:ℝ)] with B hb hB
    have hh := log_le_log (exp_pos _) hb.1
    rw [log_exp] at hh
    exact (lt_div_iff₀ hB).mpr (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (by linarith [(lt_min_iff.mp hδ).2]) hB) hh)
  · intro a ha
    obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min hα (show 0 < a+α by linarith))
    filter_upwards [h δ hd (lt_min_iff.mp hδ).1,eventually_gt_atTop (0:ℝ)] with B hb hB
    have hh := log_le_log ((exp_pos _).trans_le hb.1) hb.2
    rw [log_exp] at hh
    exact (div_lt_iff₀ hB).mpr (lt_of_le_of_lt hh
      (mul_lt_mul_of_pos_right (by linarith [(lt_min_iff.mp hδ).2]) hB))

variable {S A I Z : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype Z] [Nonempty Z]
    [Fintype I] (P : Block S A) (Q : Law Z A) (L : I → Z → A → List ℝ) (o : Z)

theorem surplus_loss {α δ : ℝ} (hd : 0 < δ) (hdα : δ < α)
    (hm : meanSurplus Q L o) (hα : leastRoot Q L α)
    {i : S} {z : Z} (hw : ∀ w, P.eigen.law.weightPath i w = Q.weightPath z w) :
    ∀ᶠ B in atTop, 0 < factor (P.mass i (paid Q L B z 0)) ∧
      exp (-(α+δ)*B) ≤ log (P.eigen.root / factor (P.mass i (paid Q L B z 0))) ∧
      log (P.eigen.root / factor (P.mass i (paid Q L B z 0))) ≤ exp (-(α-δ)*B) := by
  have hc := mul_pos (zero_lt_one.trans_le P.distortion_ge) (exp_pos 1)
  filter_upwards [P.surplus_mass Q L o hd hdα hm hα hw] with B hB
  exact loss_bounds P.eigen.pos (inv_pos.mpr hc) hc hB

theorem surplus_limit {α : ℝ} (ha : 0 < α) (hm : meanSurplus Q L o) (hα : leastRoot Q L α)
    {i : S} {z : Z} (hw : ∀ w, P.eigen.law.weightPath i w = Q.weightPath z w) :
    Tendsto (fun B => log (log (P.eigen.root / factor (P.mass i (paid Q L B z 0)))) / B)
      atTop (𝓝 (-α)) :=
  log_limit (f := fun B => log (P.eigen.root / factor (P.mass i (paid Q L B z 0)))) ha
    fun _ hd hdα => (P.surplus_loss Q L o hd hdα hm hα hw).mono fun _ hb => hb.2

end RenewableSelfRevision.Perron.Block
