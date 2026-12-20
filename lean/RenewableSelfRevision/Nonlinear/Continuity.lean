import RenewableSelfRevision.Nonlinear.ScalePressure

/-! A modulus of continuity on drift families bounded just on the
acceptance region. The Lipschitz constants may differ arbitrarily. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real Filter Topology
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {K H : ℝ≥0} {b c : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {C d : ℝ}
  (hs : Function.Surjective D) (hg : Domain G)

theorem ordered_zero : Ordered (0 : (κ → ℝ) → (κ → ℝ)) :=
  ordered zero_lip fun _ _ _ _ _ _ => le_rfl

include hs hg

theorem loss_bounded (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)},
      LipschitzWith K b → Ordered b → (∀ x ∈ G, ‖b x‖ ≤ M) → loss D b G ≤ R := by
  obtain ⟨C,hC,h⟩ := change_bound hs
  have hn := loss_nonneg D hs zero_lip ordered_zero hg
  refine ⟨2*loss D 0 G + C*M^2 + 1,by positivity,?_⟩
  intro K b hb ho hm
  have ha := h 0 b G M fun x hx => by simpa using hm x hx
  have hu := loss_compare D hs zero_lip ordered_zero hg hb ho ha (p:=2) (by norm_num)
  linarith

theorem loss_modulus (hb : LipschitzWith K b) (ho : Ordered b) (hc : LipschitzWith H c)
    (ho' : Ordered c) (hC : 0 < C) (hd : 0 < d) (hd' : d ≤ 1) (ha : Change D b c G (C*d^2)) :
    dist (loss D c G) (loss D b G) ≤ d * (loss D b G + C) := by
  have hp : 1 < 1+1/d := lt_add_of_pos_right _ (by positivity)
  have he : 1-1/(1+1/d) = 1/(1+d) := by field_simp; ring
  have hf : (1+1/d-1)*(C*d^2)/2 = C*d/2 := by field_simp; ring
  have hu := loss_compare D hs hb ho hg hc ho' ha hp
  have hl := loss_compare D hs hc ho' hg hb ho ha.symm hp
  rw [he,hf,one_div] at hu hl
  rw [sub_le_iff_le_add,inv_mul_le_iff₀ (by positivity)] at hu
  rw [Real.dist_eq,abs_le]
  have hn := loss_nonneg D hs hb ho hg
  have hp' : 0 ≤ d*loss D b G := by positivity
  have hu' := mul_le_mul_of_nonneg_left hd' (show 0 ≤ C*d by positivity)
  constructor
  · have hh : loss D b G - d*loss D b G ≤ (1+d)⁻¹ * loss D b G := by
      rw [le_inv_mul_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg d) hn]
    nlinarith
  · nlinarith

theorem loss_uniform (M ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {K H : ℝ≥0} {b c : (κ → ℝ) → (κ → ℝ)},
      LipschitzWith K b → Ordered b → LipschitzWith H c → Ordered c →
      (∀ x ∈ G, ‖b x‖ ≤ M) → (∀ x ∈ G, dist (b x) (c x) ≤ d) →
      dist (loss D c G) (loss D b G) < ε := by
  obtain ⟨C,hC,h⟩ := change_bound hs
  obtain ⟨R,hR,hr⟩ := loss_bounded D hs hg M
  let d := min 1 (ε/2/(R+C))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro K H b c hb ho hc ho' hm hbc
  refine lt_of_le_of_lt (loss_modulus D hs hg hb ho hc ho' hC hd (min_le_left _ _)
    (h b c G d hbc)) ?_
  calc
    _ ≤ d*(R+C) := mul_le_mul_of_nonneg_left (add_le_add_right (hr hb ho hm) _) hd.le
    _ ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    _ < ε := half_lt_self hε

end RenewableSelfRevision.Nonlinear
