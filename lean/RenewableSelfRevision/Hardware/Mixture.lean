import RenewableSelfRevision.Hardware.Regions

open Set Real MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- Sufficient local independence after fixing an entire external drive
or a shape vector. Different lower bounds at each region are allowed. -/
theorem conditional_product {I : Type*} [Fintype I] (p L : I → ℝ)
    (hu : ∀ i, p i ≤ 1) (hl : ∀ i, L i ≤ p i) :
    1-exp (-(∑ i, L i)) ≤ 1-∏ i, (1-p i) := by
  rw [←sum_neg_distrib,exp_sum]
  exact sub_le_sub_left (prod_le_prod (fun i _ => sub_nonneg.mpr (hu i))
    (fun i _ => by linarith [add_one_le_exp (-(L i)),hl i])) _

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- z is n times the pattern lower bound (e.g. g x²) and Q the total over
regions of conditional subsequent success probabilities, divided by n.
The drive need not have finite support. -/
theorem common_drive (Q H : Ω → ℝ)
    (hq : Measurable Q) (hi : Integrable Q μ) (hj : Integrable H μ)
    (hu : ∀ x, Q x ≤ 1) (hp : ∀ x, 0 ≤ H x) {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z)
    (he : c ≤ ∫ x, Q x ∂μ) (hh : ∀ x, 1-exp (-(z*Q x)) ≤ H x) :
    c/2 ≤ μ.real {x | c/2 ≤ Q x} ∧ c/2*(1-exp (-(z*c/2))) ≤ ∫ x, H x ∂μ := by
  let D := {x | c/2 ≤ Q x}
  have hm : MeasurableSet D := measurableSet_le measurable_const hq
  have hb : ∫ x, Q x ∂μ ≤ ∫ x, c/2 + D.indicator (1 : Ω → ℝ) x ∂μ := by
    refine integral_mono hi ((integrable_const _).add ((integrable_const _).indicator hm)) ?_
    intro x
    by_cases h : x ∈ D
    · simp [h];linarith [hu x]
    simp [h]
    exact (lt_of_not_ge h).le
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),integral_const,
    integral_indicator_one hm,measureReal_univ_eq_one,one_smul] at hb
  have hd : c/2 ≤ μ.real D := by linarith
  have hs : 0 ≤ 1-exp (-(z*c/2)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine ⟨hd,(mul_le_mul_of_nonneg_right hd hs).trans ?_⟩
  rw [←smul_eq_mul,←integral_indicator_const _ hm]
  apply integral_mono ((integrable_const _).indicator hm) hj
  intro x
  by_cases h : x ∈ D
  · rw [indicator_of_mem h]
    refine le_trans (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg ?_)) _) (hh x)
    exact le_trans (by rw [mul_div_assoc]) (mul_le_mul_of_nonneg_left h hz)
  rw [indicator_of_notMem h]
  exact hp x

omit [IsProbabilityMeasure μ] in
theorem chance_cap {S : Set Ω} (A : I → Set Ω) (h : ∀ j, A j ⊆ S)
    (hs : μ S ≠ ⊤) (hp : μ.real S = 1/2) : μ.real (⋃ j, A j) ≤ 1/2 :=
  (measureReal_mono (iUnion_subset h) hs).trans_eq hp

theorem drive_factor {D S : Set Ω} {r : ℝ} (hd : μ.real D = r)
    (hs : 0 < μ.real D) (p : ℝ) (hp : p ≤ μ.real (S ∩ D) / μ.real D) :
    r*p ≤ μ.real S := by
  rw [←hd,mul_comm]
  exact ((le_div_iff₀ hs).mp hp).trans (measureReal_mono inter_subset_left)

/-- Explicit two-cell coupling. The first impacts have opposite adhesion.
All subsequent draws use independent fresh fair marks. -/
def retain (first : Bool) (later : List Bool) (n : ℕ) :=
  n ≠ 0 ∧ (first = true ∨ true ∈ later.take (n-1))

theorem opposite {b : Bool} {u v : List Bool} {m n : ℕ}
    (h : retain b u m) (k : retain (!b) v n) : 3 ≤ m+n := by
  by_contra ht
  have h1 := h.1
  have h2 := k.1
  have hm : m = 1 := by omega
  have hn : n = 1 := by omega
  cases b <;> simp [retain,hm,hn] at h k

omit [IsProbabilityMeasure μ] in
theorem third_tail {x : ℝ} (hx : 0 ≤ x) (A : I → Set Ω) [Fintype I]
    (h : ∀ j, μ.real (A j) ≤ ∑' n, RenewableSelfRevision.Predictor.poisson (2*x) (n+3)) :
    μ.real (⋃ j, A j) ≤ (Fintype.card I:ℝ)*(2*x)^3/6 := by
  refine (measureReal_iUnion_fintype_le A).trans ((sum_le_sum
    (s:=univ) (fun j _ => (h j).trans (factorial_bound (by positivity) 3))).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  norm_num [Nat.factorial]; ring

end RenewableSelfRevision.Hardware
