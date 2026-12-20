import RenewableSelfRevision.Nonlinear.Kernel

/-! Composition of the one-step Hölder comparison. The drift change is
needed only at allowed states. The per-step penalty adds to exactly the
penalty for the full elapsed time. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {b c : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) (h : ℝ≥0)
  {q p A r : ℝ}

def Change (b c : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (A : ℝ) :=
  ∀ x ∈ G, ∃ g, drift D g = b x-c x ∧ (energy D g:ℝ) ≤ A

omit [DecidableEq ι] in
theorem power_compare (hq : 0 < q) (hc : Continuous c) (hG : IsClosed G) {x : κ → ℝ}
    (hx : x ∈ G) (n : ℕ)
    (hi : ∀ y, sampled D h b G n y ≤ exp r * (sampled D h c G n y)^(1/q)) :
    (∫ w, (sampled D h b G n (step c h (w h) x))^q ∂law D)^(1/q) ≤
      exp r * (sampled D h c G (n+1) x)^(1/q) := by
  have he (y : κ → ℝ) : (sampled D h b G n y)^q ≤ exp r ^ q * sampled D h c G n y := by
    refine (rpow_le_rpow (sampled_unit ..).1 (hi y) hq.le).trans_eq ?_
    rw [mul_rpow (exp_pos _).le (rpow_nonneg (sampled_unit ..).1 _),one_div,
      rpow_inv_rpow (sampled_unit ..).1 hq.ne']
  have hf := (sampled_integrable D h hc hG x n).const_mul ((exp r)^q)
  have hg := integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    rpow_nonneg (sampled_unit ..).1 q) hf (Eventually.of_forall fun _ => he _)
  rw [integral_const_mul,← sampled_step D h hc hG hx] at hg
  refine (rpow_le_rpow (integral_nonneg (fun _ => rpow_nonneg (sampled_unit ..).1 _)) hg
    (by positivity : 0 ≤ 1/q)).trans_eq ?_
  rw [mul_rpow (rpow_nonneg (exp_pos _).le _) (sampled_unit ..).1,one_div,
    rpow_rpow_inv (exp_pos _).le hq.ne']

theorem sampled_compare (hpq : p.HolderConjugate q)
    (hb : Continuous b) (hc : Continuous c) (hG : IsClosed G)
    (ha : Change D b c G A) (n : ℕ) (x : κ → ℝ) :
    sampled D h b G n x ≤ exp ((p-1)*((n:ℝ)*h)*A/2) * (sampled D h c G n x)^(1/q) := by
  have hp := sub_pos.mpr (Real.holderConjugate_iff.mp hpq).1
  have hq := one_pos.trans (Real.holderConjugate_iff.mp hpq.symm).1
  induction n generalizing x with
  | zero =>
    by_cases hx : x ∈ G
    · simp [sampled_start D h _ hx]
    · rw [sampled_out D h _ hx]
      exact mul_nonneg (exp_pos _).le (rpow_nonneg (sampled_unit ..).1 _)
  | succ n ih =>
    by_cases hx : x ∈ G
    · obtain ⟨g,hg,hg'⟩ := ha x hx
      refine (sampled_holder D h hpq hb hG hx n g hg).trans ?_
      refine (mul_le_mul_of_nonneg_left (power_compare D h hq hc hG hx n ih) (exp_pos _).le).trans ?_
      rw [← mul_assoc,← Real.exp_add,Nat.cast_succ]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (rpow_nonneg (sampled_unit ..).1 _)
      linarith only [mul_le_mul_of_nonneg_left hg' (mul_nonneg hp.le h.coe_nonneg)]
    · rw [sampled_out D h _ hx]
      exact mul_nonneg (exp_pos _).le (rpow_nonneg (sampled_unit ..).1 _)

end RenewableSelfRevision.Nonlinear
