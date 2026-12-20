import RenewableSelfRevision.HistoricalTransitionAudit.Absorption
import RenewableSelfRevision.HistoricalInformation.Circuit

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Certificate
open Real HistoricalDynamics Renewal MeasureTheory Finset Set
open scoped ENNReal Classical

theorem overestimate {t : ℝ} (ht : 0 < t) :
    pulse 1 1 t < 1 / 1 * (1-exp (-(1:ℝ)*t)) := by
  rw [pulse_eq _ one_pos zero_le_one,
    show -((1:ℝ)+1)*t = -t + -t by ring,exp_add]
  have h := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  field_simp
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

variable {S : Type*} [MeasurableSpace S] {k : ℕ} {h : ℝ}
    (ν : ℕ → Measure S) [∀ i, IsFiniteMeasure (ν i)]
    (a b : ℕ → S → ℝ)
    (w : ℕ → ℝ)

def amount (l L t : ℝ) := l/L * (1-exp (-L*t))

theorem conditional {M : Measure S} [IsFiniteMeasure M] {c : ℝ}
    {f : S → ℝ} (hi : Integrable f M) (hc : ∀ᵐ s ∂M,c ≤ f s) :
    M.real Set.univ*c ≤ ∫ s,f s ∂M := by
  rw [←smul_eq_mul,←integral_const]
  exact integral_mono_ae (integrable_const _) hi hc

theorem product (hk : 0 < k) (hh : 0 < h) (rate Λ : ℕ → ℝ)
    (h0 : w 0 = 1)
    (hw : ∀ i < k, w i = (ν i).real Set.univ)
    (hp : ∀ i < k, 0 < rate i ∧ 0 < Λ i)
    (hl : ∀ i < k,∀ᵐ s ∂ν i,rate i ≤ a i s ∧ 0 ≤ b i s ∧ a i s+b i s ≤ Λ i)
    (hi : ∀ i < k,Integrable (fun s => pulse (a i s) (b i s) (h/k)) (ν i))
    (hr : ∀ i < k,(∫ s,pulse (a i s) (b i s) (h/k) ∂ν i) ≤ w (i+1)) :
    let c := ∏ i ∈ range k, amount (rate i) (Λ i) (h/k)
    0 < c ∧ c ≤ w k := by
  have ht : 0 < h/k := by positivity
  have he (i) (hi : i < k) : 0 < amount (rate i) (Λ i) (h/k) :=
    mul_pos (div_pos (hp i hi).1 (hp i hi).2)
      (sub_pos.mpr (exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hp i hi).2) ht)))
  refine ⟨prod_pos fun i h => he i (mem_range.mp h),?_⟩
  suffices hh : ∀ n ≤ k,(∏ i ∈ range n, amount (rate i) (Λ i) (h/k)) ≤ w n from hh k le_rfl
  intro n hn
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [prod_range_succ]
    apply le_trans (mul_le_mul_of_nonneg_right (ih (by omega)) (he n hn).le)
    rw [hw n hn]
    exact (conditional (hi n hn) ((hl n hn).mono (fun s h' =>
      allRateBound (hp n hn).1 h'.1 h'.2.1 h'.2.2 ht))).trans (hr n hn)

theorem repair {a b rate Λ : ℝ} (hl : 0 < rate) (ha : rate ≤ a) (hb : 0 ≤ b)
    (hc : b ≤ Λ) (ht : 0 < h) :
    0 < amount rate (rate+Λ) h ∧ amount rate (rate+Λ) h ≤ pulse a b h := by
  refine ⟨?_,competitorBound hl ha hb hc ht⟩
  rw [amount,←pulse_eq h hl (hb.trans hc)]
  exact pulse_pos hl (hb.trans hc) ht

end RenewableSelfRevision.HistoricalTransitionAudit.Certificate

