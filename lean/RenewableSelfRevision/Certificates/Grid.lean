import RenewableSelfRevision.Certificates.Bridge

/-! Resolve the parity, spill cap and positive denominator on the whole
declared long-time rectangle. The integer tests do not require logarithms. -/
noncomputable section
namespace RenewableSelfRevision.Certificates
open RenewableSelfRevision.Triangle Real
namespace Entry

variable {b t : ℕ} {ε : ℝ}

abbrev safety (Q : Entry b 1) :=
  Q.orig ≤ 2^20 * Q.least ∧ 20*Q.d + 10^8 * Q.hi < 10^8 * Q.d

theorem lower_positive (Q : Entry b 1) (hq : Q.checks) (hz : Q.safety)
    (ht : 10^8 ≤ t) : 0 < Q.lbB (t:=t) := by
  have d : 0 < (Q.d:ℝ) := by exact_mod_cast hq.2.2.1
  have c : 0 < (Q.least:ℝ) := by exact_mod_cast hq.2.2.2.1
  have hi : 0 < Q.high := div_pos (by exact_mod_cast hq.2.1) d
  have o : 0 < Q.scaleA := by
    unfold scaleA
    rw [← Q.as_alpha hq]
    exact (Q.cert hq).Apos
  have ha : Q.scaleA ≤ 2^20 := (div_le_iff₀ c).mpr (by exact_mod_cast hz.1)
  have hc : log Q.scaleA ≤ 20 := by
    have e := log_le_log o ha
    rw [log_pow] at e
    norm_num only [Nat.cast_ofNat] at e
    linarith only [e, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (20:ℝ)*Q.d + 10^8 * Q.hi < 10^8 * Q.d := by exact_mod_cast hz.2
  have hgap : (20:ℝ) < 10^8*(1-Q.high) := by
    unfold high
    field_simp
    linarith only [he]
  have hlt : 0 < 1-Q.high := by linarith only [hgap]
  have ht' : (10:ℝ)^8 ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith only [ht']
  have hu : log Q.scaleA < t * (1-Q.high) :=
    hc.trans_lt (hgap.trans_le (mul_le_mul_of_nonneg_right ht' hlt.le))
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [sub_pos,div_lt_iff₀ ht0]
  have hu' := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hi) ht0.le
  linarith only [hu,hu']

theorem budget_grid (hb : b ≤ 2048) (ht : 10^8 ≤ t)
    (he : 0 ≤ ε) (hs : ε ≤ 1/10000) : budget b t ε < t := by
  have h : (0:ℝ) ≤ width t ε := by unfold width; positivity
  have f := Nat.floor_le h
  have e := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (t:ℝ))
  have small : (b:ℝ) ≤ 2048 := by exact_mod_cast hb
  have tall : (10:ℝ)^8 ≤ t := by exact_mod_cast ht
  have ub : (b:ℝ)+⌊width t ε⌋₊ < t := by
    unfold width at *
    linarith only [f,e,small,tall]
  unfold budget
  exact_mod_cast ub

def allWindows (P : Entry b 0) (Q : Entry b 1) : Prop :=
  ∀ (t : ℕ) (ε : ℝ), 10^8 ≤ t → 4 ∣ t → 0 ≤ ε → ε ≤ 1/10000 →
    0 < mass (measured b false ε t) t ∧
    0 < mass (measured b true ε t) t ∧ 0 < physicalCost b true ε t ∧
    P.lbA (t:=t) (ε:=ε) / Q.ubB (t:=t) ≤
      physicalCost b false ε t / physicalCost b true ε t ∧
    physicalCost b false ε t / physicalCost b true ε t ≤
      P.ubA (t:=t) / Q.lbB (t:=t)

theorem grid_ratio (P : Entry b 0) (Q : Entry b 1) (hp : P.checks) (hq : Q.checks)
    (hz : Q.safety) (hl : 0 < b) (hb : b ≤ 2048) : allWindows P Q := by
  intro t ε ht hf he hs
  obtain ⟨k,hk⟩ := hf
  have four : ∃ k : ℕ, t = (k+k)+(k+k) := ⟨k,by omega⟩
  have hm : 0 < budget b t ε := by unfold budget; omega
  exact physical_ratio P Q hp hq he four hm (budget_grid hb ht he hs) (lower_positive Q hq hz ht)

end Entry
end RenewableSelfRevision.Certificates
