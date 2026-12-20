import RenewableSelfRevision.Learning.Attainment
import RenewableSelfRevision.HistoricalDynamics.Epoch

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open RenewableSelfRevision.Learning MeasureTheory Set Finset

theorem transfer {p q r s ε b d α : ℝ} (hc : |p-q| ≤ ε) (hb : |r-p| ≤ b)
    (hd : |s-q| ≤ d) (hg : r+ε+b+d ≤ α) : |r-s| ≤ b+ε+d ∧ s ≤ α := by
  rw [abs_le] at hc hb hd ⊢
  constructor
  · constructor <;> linarith [hc.1,hc.2,hb.1,hb.2,hd.1,hd.2]
  linarith [hc.1,hb.1,hd.2]

theorem survival {s a : ℕ → ℝ} (h0 : s 0 = 1) (ha : ∀ i, a i ≤ 1)
    (h : ∀ i, s i - s (i+1) ≤ a i * s i) (n : ℕ) :
    ∏ i ∈ range n, (1-a i) ≤ s n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [prod_range_succ]
    exact (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (ha n))).trans (by linarith [h n])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem neverExit {A : ℕ → Set Ω} {a : ℕ → ℝ} {α : ℝ}
    (ho : ∀ i, MeasurableSet (A i))
    (h : ∀ i, μ.real (A i) ≤ a i) (hs : ∀ n, ∑ i ∈ range n, a i ≤ α) :
    max 0 (1-α) ≤ μ.real (⋃ i, A i)ᶜ := by
  have he := spending A a h hs
  refine max_le measureReal_nonneg ?_
  rw [measureReal_compl (MeasurableSet.iUnion ho),measureReal_univ_eq_one]
  linarith

theorem uncertified : ∃ p ε : ℝ, |p-(0:ℝ)| ≤ ε ∧ 0 < p+ε :=
  ⟨0,1,by norm_num⟩

theorem omitted (p q h : ℝ) : |p-q|/2 ≤ max |h-p| |h-q| := by
  have hh := abs_sub_le p h q
  rw [abs_sub_comm p h] at hh
  linarith [le_max_left |h-p| |h-q|,le_max_right |h-p| |h-q|]

theorem attainedMidpoint (p q : ℝ) :
    max |(p+q)/2-p| |(p+q)/2-q| = |p-q|/2 := by
  rw [show (p+q)/2-p = -((p-q)/2) by ring, show (p+q)/2-q = (p-q)/2 by ring,
    abs_neg,max_self,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem debit {r b : ℝ} {u : ℕ → ℝ} {N : ℕ} (h : ∀ i<N, u (i+1) ≤ u i-r+b) :
    u N ≤ u 0 - N*(r-b) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem horizon {r b m : ℝ} {u : ℕ → ℝ} {N : ℕ}
    (h : ∀ i<N, u (i+1) ≤ u i-r+b) (hm : m ≤ u N) (hr : b < r) :
    N ≤ ⌊(u 0-m)/(r-b)⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  linarith [debit h]

end RenewableSelfRevision.HistoricalFormation
