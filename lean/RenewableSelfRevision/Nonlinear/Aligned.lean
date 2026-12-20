import RenewableSelfRevision.Nonlinear.Physical

/-! A single constant handles all capacities B≥1 and all physical words.
The Euler recurrence uses B⁻² drift and B⁻¹ uncorrected usage exactly. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Markov Markov.Law Set Real Filter Topology
open scoped NNReal Classical
variable {κ S A E : Type*} [Fintype κ] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {T B M ε : ℝ} (hT : 0 ≤ T) {K : ℝ≥0}
  {b : (κ → ℝ) → (κ → ℝ)} {i : S} {u : List A} {j : ℕ}

theorem physical_tracked :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∀ hT : 0 ≤ T, ∀ B : ℝ, 1 ≤ B → ∀ i u,
      Tracked (1/B^2) (C/B) (Wiener.project X T (Q.scaledPath (Q.correct o Y) i T B u))
        (horizon T B) (clock hT B) id (readUse Q Y X i B u) := by
  obtain ⟨U,hU,hu⟩ := finite_bound (fun p => ‖Q.corrector o (Q.row Y) p‖)
  obtain ⟨R,hR,hr⟩ := finite_bound (fun p : S × A => ‖Q.correct o Y p.1 p.2‖)
  let C := 1+‖X‖*(R+2*U)
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have h1 : ‖X‖*(2*U) ≤ C := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hR.le) (norm_nonneg X)).trans
      (le_add_of_nonneg_left one_pos.le)
  have h2 : ‖X‖*R ≤ C := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (norm_nonneg X)).trans
      (le_add_of_nonneg_left one_pos.le)
  refine ⟨C,one_pos.trans_le hc,?_⟩
  intro T hT B hB i u
  have hp := one_pos.trans_le hB
  refine ⟨by positivity,?_,fun j hj => (clock_step hT hp hj).le,
    clock_last hT hp,?_,?_⟩
  · have hh : 1 ≤ C*B := one_le_mul_of_one_le_of_one_le hc hB
    rw [div_le_div_iff₀ (by positivity) hp]
    exact (one_mul B).trans_le ((le_mul_of_one_le_left hp.le hh).trans_eq (by ring))
  · intro j hj
    exact (read_bound Q o Y X i hT u hp hj (fun p =>
      (le_abs_self _).trans (hu p))).trans (div_le_div_of_nonneg_right h1 hp.le)
  · intro r s hs
    exact (physical_osc Q _ X i u hp (fun i a => (le_abs_self _).trans
      (hr (i,a))) hR.le r s hs).trans (div_le_div_of_nonneg_right h2 hp.le)

theorem physical_match (hb : LipschitzWith K b) (hM : 0 ≤ M) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ B in atTop, ∀ i u y,
      Euler (horizon T B) b (clock hT B) id (readUse Q Y X i B u) y →
      let v := flow b (y 0) (Wiener.project X T (Q.scaledPath (Q.correct o Y) i T B u))
      ((∀ j ≤ horizon T B, ‖y j‖ ≤ M) ∨ ∀ s, ‖v s‖ ≤ M) →
      Matched v (horizon T B) (clock hT B) y ε := by
  obtain ⟨C,_,hh⟩ := physical_tracked Q o Y X
  have ht := (tendsto_const_nhds.div_atTop (a:=C) (tendsto_id (α:=ℝ))).const_mul
    (localCost K b T M)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_lt_const he] with B hB heB i u y hy _ hv
  exact matched_of_slow hb hM hy (hh T hT B hB i u) heB he' hv

omit [Fintype S] [Fintype κ] in
theorem physical_euler (hB : 0 < B) {y : ℕ → κ → ℝ} (hx : 0 ≤ y 0)
    (hy : ∀ j < horizon T B,
      y (j+1) = 0 ⊔ (y j + (readUse Q Y X i B u (j+1) - readUse Q Y X i B u j) +
        (1/B^2) • b (y j))) :
    Euler (horizon T B) b (clock hT B) id (readUse Q Y X i B u) y := by
  refine ⟨by rw [clock_eq hT hB (Nat.zero_le _)]; simp,?_,fun _ _ => le_rfl,
    by simp [readUse,partialSum,accumulated],hx,?_⟩
  · intro j hj
    have hg : 0 ≤ stepSize (clock hT B) j := (show 0 ≤ 1/B^2 by positivity).trans_eq
      (clock_step hT hB hj).symm
    exact (show (clock hT B j).val ≤ (clock hT B (j+1)).val from sub_nonneg.mp hg)
  · intro j hj
    rw [clock_step hT hB hj]
    exact hy j hj

end RenewableSelfRevision.Nonlinear
