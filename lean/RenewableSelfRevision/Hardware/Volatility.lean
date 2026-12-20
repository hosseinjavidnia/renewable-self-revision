import RenewableSelfRevision.Hardware.Commission

open Set Real MeasureTheory ProbabilityTheory Filter Topology
open RenewableSelfRevision.Formation RenewableSelfRevision.Renewal
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Hardware.Exchange

/-- All entries are at the low member. Include waste, exports and
expiry. 'optional' may be dropped to give the most favourable bound. -/
theorem deficit (n : ℕ) (stock input output need optional : ℕ → ℝ)
    (hs : 0 ≤ stock n) (ho : ∀ i < n, 0 ≤ optional i)
    (h : ∀ i < n, stock (i+1)-stock i = input i-output i-need i-optional i)
    (hd : stock 0 + (∑ i ∈ Finset.range n, input i) - (∑ i ∈ Finset.range n, output i) <
      ∑ i ∈ Finset.range n, need i) : False := by
  have he := Finset.sum_congr (s₁:=Finset.range n) rfl fun i hi =>
    h i (Finset.mem_range.mp hi)
  rw [Finset.sum_range_sub, Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib] at he
  linarith [Finset.sum_nonneg (s:=Finset.range n) fun i hi => ho i (Finset.mem_range.mp hi)]

theorem shortfall (K cost : ℕ) (h : cost ≤ K) :
    let B := 2*K+2
    let r := B+1
    3*r ≤ 3*r+B-cost ∧ 0 < r ∧
    ¬bothPaid (3*r+B) 0 cost r false ∧
    bothPaid (3*r+B) 0 cost r true ∧
    bothPaid (2*r+B) r cost r false ∧ ¬bothPaid (2*r+B) r cost r true :=
  ⟨by omega,by omega,fun e => Bool.false_ne_true ((first_split K cost h false).mp e), (first_split K cost h true).mpr rfl,
    (second_split K cost h false).mpr rfl,fun e => Bool.false_ne_true ((second_split K cost h true).mp e).symm⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Arrival only on reached periods. No independence across periods. -/
theorem isolated (reached lack : ℕ → Set Ω) {p : ℝ} (hp : p ≤ 1)
    (hm : ∀ i, MeasurableSet (lack i))
    (h : ∀ i, p*μ.real (reached i) ≤ μ.real (reached i ∩ lack i))
    (hn : ∀ i, reached (i+1) ⊆ reached i \ lack i)
    (n : ℕ) : μ.real (reached n) ≤ (1-p)^n := by
  refine Formation.reach reached (sub_nonneg.mpr hp) ?_ n
  intro i
  have he := measureReal_inter_add_diff (μ:=μ) (s:=reached i) (hm i)
  exact (measureReal_mono (hn i)).trans (by linarith [h i])

theorem alternating (j k : ℕ) (h : j%2 = k%2) : (j+1)%2 ≠ k%2 := by omega

theorem coupled {S : Type} [MeasurableSpace S] (E : Set S) (hE : MeasurableSet E)
    (ν : Measure S) (hν : ν E = 1) (K : Kernel S S)
    (h : ∀ s ∈ E, ENNReal.ofReal 0.91 ≤ K s E) (n : ℕ) :
    ENNReal.ofReal (0.91^n) ≤ advance (List.replicate n K) ν E := by
  have ht := advance_lower (List.replicate n K) ν hE
    (p:=ENNReal.ofReal 0.91) (by intro k hk; obtain rfl := (List.mem_replicate.mp hk).2;exact h)
  simpa only [List.length_replicate,hν,mul_one,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 0.91)]
    using ht

theorem separation {p : ℝ} (hp : p ∈ Ioc (0.09:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    (1-p)^n < 0.91^n :=
  pow_lt_pow_left₀ (by linarith [hp.1]) (sub_nonneg.mpr hp.2) hn.ne'

end RenewableSelfRevision.Hardware.Exchange
