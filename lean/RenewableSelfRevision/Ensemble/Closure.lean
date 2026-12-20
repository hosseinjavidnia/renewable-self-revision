import RenewableSelfRevision.Ensemble.Lift

open Set Real Filter Topology MeasureTheory ProbabilityTheory RenewableSelfRevision.Formation RenewableSelfRevision.Renewal
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Ensemble.Grip

variable {S : Type} [MeasurableSpace S] {E : Set S} {K T : Kernel S S}
    {L : ℝ}

/-- T is the subkernel for actual reversal, paid change, supply and
operator restoration. K additionally allows a correctly performed stay. -/
theorem restored (hE : MeasurableSet E) (ν : Measure S)
    (hk : ∀ x ∈ E, ENNReal.ofReal L ≤ K x E) (n : ℕ) :
    ν E * (ENNReal.ofReal L)^n ≤ advance (List.replicate n K) ν E := by
  have he := advance_lower (List.replicate n K) ν hE
    (p:=ENNReal.ofReal L) (fun J hj => (List.eq_of_mem_replicate hj).symm ▸ hk)
  simpa [mul_comm] using he

theorem exercise (hE : MeasurableSet E) (ν : Measure S)
    (hk : ∀ x ∈ E, ENNReal.ofReal L ≤ K x E)
    (ht : ∀ x ∈ E, ENNReal.ofReal (L/2) ≤ T x E) (n : ℕ) :
    ν E * (ENNReal.ofReal L)^n * (ENNReal.ofReal (L/2))^2 ≤
      advance [T,T] (advance (List.replicate n K) ν) E :=
  (mul_le_mul' (restored hE ν hk n) le_rfl).trans (restored hE _ ht 2)

theorem opportunity {u q s l₀ l₁ l : ℝ}
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hs : s ∈ Icc (0:ℝ) 1) (h₀ : l ≤ l₀) (h₁ : l*s ≤ l₁) :
    u*q*l*s ≤ u*q*((l₀+l₁)/2) ∧ u*q*l*s/2 ≤ u*q*l₁/2 := by
  have he := (mul_le_of_le_one_right hl hs.2).trans h₀
  have hh := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu hq)
  constructor <;> linarith [mul_le_mul_of_nonneg_left he (mul_nonneg hu hq)]

/-- The extra testing mass is held independent of the duration. Thus
conditioning on future capability and demanding frequent changes may
be imposed together using the full stock at the end of the run. -/
theorem separation {R b p : ℝ} (hb : 0 ≤ b) (hr : b < R)
    (hl : R < L) (hp : 0 < p) (active disabled : ℕ → ℝ)
    (ha : active 0 ≤ 1) (hd : disabled 0 ≤ 0)
    (h : ∀ i, active (i+1) ≤ R*active i)
    (hw : ∀ i, disabled (i+1) ≤ b*disabled i+active i) :
    ∀ᶠ n in atTop, active n+disabled n < p/2*L^n*(L/2)^2 := by
  have he := hb.trans hr.le
  have hh := he.trans_lt hl
  have hf : 0 < p/2*(L/2)^2 := by positivity
  filter_upwards [suppress (K:=1+(R-b)⁻¹) he hl hf] with n hn
  apply lt_of_le_of_lt (exits hb hr _ _ ha hd h hw n).2.2
  rwa [mul_right_comm]

end RenewableSelfRevision.Ensemble.Grip
