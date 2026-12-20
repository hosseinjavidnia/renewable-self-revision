import RenewableSelfRevision.Renewal.Exposure

/-!
Sharpness of the lower bound for a serviced, correct change. The input
fixes joint masses of match versus failure to match and service versus
failure to serve. The only other given margin is the opposite late load.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Renewal.LiveCells

/-- All route probabilities are evaluated on their own conditioning events.
No conditional fraction on a null event need be formed. -/
theorem service_exact (c : LiveCells) {G u a s b₀ b₁ p h l D₀ D₁ extra : ℝ}
    (hp : c.matched = c.live * p) (hh : c.mso + c.msi = c.matched * h)
    (hl : c.wso + c.wsi = c.wrong * l)
    (hd₀ : D₀ = G * (1-u) * b₀) (hd₁ : D₁ = G * u * (1-a) * b₁)
    (hr : c.live = G * u * a * s) :
    D₀ + D₁ + c.service + extra =
      G * ((1-u)*b₀ + u*((1-a)*b₁ + a*s*(p*h+(1-p)*l))) + extra := by
  have hw : c.wrong = c.live - c.matched := by unfold live; ring
  unfold service
  rw [add_assoc (c.mso + c.msi), hh, hl, hw, hp, hr, hd₀, hd₁]
  ring

private theorem split_mass {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : s ≤ a+b) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧ x + y = s := by
  rcases le_total s a with h | h
  · exact ⟨s, 0, hs, h, le_rfl, hb, add_zero _⟩
  · exact ⟨a, s-a, ha, le_rfl, sub_nonneg.mpr h, by linarith, by ring⟩

theorem sharp {A B C D O : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (ho : 0 ≤ O) (ht : O ≤ A+B+C+D) :
    ∃ c : LiveCells, c.mso+c.msi = A ∧ c.mfo+c.mfi = B ∧
        c.wso+c.wsi = C ∧ c.wfo+c.wfi = D ∧ c.opposite = O ∧
        c.mso = max 0 (A + O - (A+B+C+D)) := by
  let k := max 0 (A + O - (A+B+C+D))
  have hk : 0 ≤ k := le_max_left _ _
  have hkA : k ≤ A := max_le ha (by linarith)
  have hkO : k ≤ O := max_le ho (by linarith)
  have hko : A + O - (A+B+C+D) ≤ k := le_max_right _ _
  obtain ⟨x, y, hx, hxB, hy, hyCD, hxy⟩ :=
    split_mass hb (add_nonneg hc hd) (sub_nonneg.mpr hkO) (by linarith)
  obtain ⟨z, w, hz, hzC, hw, hwD, hzw⟩ := split_mass hc hd hy hyCD
  refine ⟨⟨k, A-k, x, B-x, z, C-z, w, D-w, hk, sub_nonneg.mpr hkA, hx,
    sub_nonneg.mpr hxB, hz, sub_nonneg.mpr hzC, hw, sub_nonneg.mpr hwD⟩,
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  · change k + (A-k) = A
    ring
  · change x + (B-x) = B
    ring
  · change z + (C-z) = C
    ring
  · change w + (D-w) = D
    ring
  · change k + x + z + w = O
    linarith

end RenewableSelfRevision.Renewal.LiveCells
