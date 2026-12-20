import RenewableSelfRevision.Recovery.Shares
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Spending
variable {s : ℝ} {R : ℕ → Set Ω} {Y : ℕ → Ω → ℝ} {j : ℕ}

def fund (R : ℕ → Set Ω) (s : ℝ) (Y : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) :=
  if n ≤ j then (R n).indicator (fun _ => (s^n)⁻¹) ω
  else (R j).indicator (fun ω => (s^j)⁻¹*Y n ω) ω

theorem before (hn : n ≤ j) :
    fund R s Y j n = (R n).indicator (fun _ => (s^n)⁻¹) := by
  ext ω; simp [fund,hn]

theorem after (h0 : Y j = 1) (hn : j ≤ n) :
    fund R s Y j n = (R j).indicator (fun ω => (s^j)⁻¹*Y n ω) := by
  rcases hn.eq_or_lt with rfl|h
  · rw [before le_rfl,h0];simp
  ext ω;simp [fund,not_le.mpr h]

variable [IsProbabilityMeasure μ]

theorem fund_super (hs : 0 < s) (hm : ∀ i, MeasurableSet[F i] (R i))
    (hr : ∀ i A, MeasurableSet[F i] A → μ.real (A ∩ R (i+1)) ≤ s*μ.real (A ∩ R i))
    (h0 : Y j = 1) (hy : Supermartingale Y F μ) :
    Supermartingale (fund R s Y j) F μ := by
  refine supermartingale_of_setIntegral_succ_le ?_ ?_ ?_
  · intro i
    rcases le_total i j with hi|hi
    · rw [before hi]
      exact stronglyMeasurable_const.indicator (hm i)
    rw [after h0 hi]
    exact (stronglyMeasurable_const.mul (hy.1 i)).indicator
      (F.mono hi _ (hm j))
  · intro i
    rcases le_total i j with hi|hi
    · rw [before hi]
      exact (integrable_const _).indicator (F.le i _ (hm i))
    rw [after h0 hi]
    exact ((hy.integrable i).const_mul _).indicator (F.le j _ (hm j))
  intro i A ha
  rcases lt_or_ge i j with hi|hi
  · rw [before hi, before hi.le, setIntegral_indicator (F.le (i+1) _ (hm _)),
      setIntegral_indicator (F.le i _ (hm _)),setIntegral_const,setIntegral_const,
      smul_eq_mul,smul_eq_mul,←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀
      (by positivity) (by positivity),pow_succ]
    linarith [mul_le_mul_of_nonneg_right (hr i A ha) (pow_pos hs i).le]
  rw [after h0 (hi.trans (Nat.le_succ i)),after h0 hi,
    setIntegral_indicator (F.le j _ (hm j)),setIntegral_indicator (F.le j _ (hm j)),
    integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hy.setIntegral_le (Nat.le_succ i)
    (ha.inter (F.mono hi _ (hm j)))) (by positivity)

omit [IsProbabilityMeasure μ] in
theorem crossing (hs : 0 < s) (h0 : Y j = 1) (hγ : 0 < α) (hn : j ≤ n) (ω : Ω) :
    1/(α*s^j) ≤ fund R s Y j n ω ↔ ω ∈ R j ∧ 1/α ≤ Y n ω := by
  rw [after h0 hn]
  by_cases h : ω ∈ R j
  · rw [indicator_of_mem h,and_iff_right h]
    field_simp
  rw [indicator_of_notMem h]
  simp [h];positivity


theorem allocation (hs : 0 < s) (hm : ∀ i, MeasurableSet[F i] (R i))
    (hr : ∀ i A, MeasurableSet[F i] A → μ.real (A ∩ R (i+1)) ≤ s*μ.real (A ∩ R i))
    (h0 : Y j = 1) (hy : Supermartingale Y F μ) (hn : 0 ≤ Y) (hγ : 0 < α) :
    μ.real (R j ∩ {ω | ∃ n ≥ j, 1/α ≤ Y n ω}) ≤ α*s^j := by
  have h₀ : ∫ ω, fund R s Y j 0 ω ∂μ ≤ 1 := by
    rw [before (Nat.zero_le j),integral_indicator (F.le 0 _ (hm 0)),setIntegral_const]
    simpa using (measureReal_le_one (μ:=μ) (s:=R 0))
  have h₁ : 0 ≤ fund R s Y j := by
    intro k ω
    change 0 ≤ fund R s Y j k ω
    rcases le_total k j with h|h
    · rw [before h]
      exact indicator_nonneg (fun _ _ => by positivity) ω
    rw [after h0 h]
    exact indicator_nonneg (fun w _ => mul_nonneg (by positivity) (hn k w)) ω
  have hh := ville_nat (fund_super hs hm hr h0 hy) (by positivity : 0 < 1/(α*s^j)) h₁ h₀
  rw [one_div_one_div] at hh
  refine (measureReal_mono ?_).trans hh
  rintro ω ⟨hw,n,hj,h⟩
  exact ⟨n,(crossing hs h0 hγ hj ω).mpr ⟨hw,h⟩⟩

end Spending
end RenewableSelfRevision.Recovery
