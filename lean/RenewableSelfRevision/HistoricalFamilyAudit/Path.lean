import RenewableSelfRevision.HistoricalFamilyAudit.Resolvent

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- λ bounds the selected rate below, Λ bounds the full hazard above. -/
theorem word {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    (n : ℕ) (E : ℕ → Set Ω) (start : μ.real (E 0) = 1)
    (v r : ℕ → ℝ)
    (step : ∀ j < n,l ≤ v j ∧ v j ≤ r j ∧ r j ≤ L ∧
      μ.real (E (j+1))*r j = μ.real (E j)*v j)
    (H : Set Ω) (hit : E n ⊆ H) :
    0 < (l/L)^n ∧ (l/L)^n ≤ μ.real H := by
  have he (k : ℕ) (hk : k ≤ n) : (l/L)^k ≤ μ.real (E k) := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      obtain ⟨hlv,_,hr,eq⟩ := step k hk
      rw [pow_succ,← mul_div_assoc,div_le_iff₀ hL]
      calc
        _ ≤ μ.real (E k)*v k :=
          mul_le_mul (ih (by omega)) hlv hl.le measureReal_nonneg
        _ = _ := eq.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hr measureReal_nonneg
  exact ⟨by positivity, (he n le_rfl).trans (measureReal_mono hit)⟩

/-- An upper bound on competing hazards alone gives a different denominator. -/
theorem competing {l U : ℝ} (hl : 0 < l) (hU : 0 ≤ U)
    (n : ℕ) (E : ℕ → Set Ω) (start : μ.real (E 0) = 1)
    (v r : ℕ → ℝ)
    (step : ∀ j < n,l ≤ v j ∧ 0 ≤ r j ∧ r j ≤ U ∧
      μ.real (E (j+1))*(v j+r j) = μ.real (E j)*v j)
    (H : Set Ω) (hit : E n ⊆ H) :
    0 < (l/(l+U))^n ∧ (l/(l+U))^n ≤ μ.real H := by
  have he (k : ℕ) (hk : k ≤ n) : (l/(l+U))^k ≤ μ.real (E k) := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      obtain ⟨hlv,hr0,hr,eq⟩ := step k hk
      have hv := hl.trans_le hlv
      have hh : l/(l+U) ≤ v k/(v k+r k) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul hlv hr hr0 hv.le]
      rw [pow_succ]
      apply le_trans (mul_le_mul (ih (by omega)) hh (by positivity) measureReal_nonneg)
      rw [← mul_div_assoc,←eq,mul_div_cancel_right₀ _ (by positivity)]
  exact ⟨by positivity,(he n le_rfl).trans (measureReal_mono hit)⟩

theorem length {n : ℕ} (hn : 0 < n) (E : ℕ) : 1 + (n-1) + 1 + E = n+E+1 := by omega

end RenewableSelfRevision.HistoricalFamilyAudit
