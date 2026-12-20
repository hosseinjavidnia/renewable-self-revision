import RenewableSelfRevision.Ensemble.Interface
import RenewableSelfRevision.Ensemble.Catalogue

open Real Set MeasureTheory Finset
open RenewableSelfRevision.Hardware RenewableSelfRevision.Formation
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Dilution

/-- Finitely many sites on a common control dilution. With
T = s one pays every indispensable one-use arrival. -/
theorem first_layer {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Marks V μ) {l h z Z : ℝ} (hl : 0 < l)
    (hh : 0 < h) (hz : z ∈ Set.Ioc (0:ℝ) Z) {T s : Finset V} (hs : s ⊆ T)
    (a : V → ℝ) (ha : ∀ i ∈ T, a i ∈ Set.Icc l h)
    (hw : ∀ i ∈ T, μ.real (M.hit i) = occupied (a i) z) :
    μ.real (M.pattern T s) ∈ Set.Icc
      ((l*exp (-(h*Z)))^s.card * exp (-(h*Z))^T.card * z^s.card)
      (h^s.card * z^s.card) := by
  have hx := hz.1
  have he (i) (hi : i ∈ T) := adhesion hl (ha i hi)
    (show z ∈ Set.Icc (0:ℝ) Z from ⟨hx.le,hz.2⟩)
  constructor
  · refine M.lower_pattern (by positivity) ⟨(exp_pos _).le,exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hh.le (hx.le.trans hz.2)))⟩ hx.le le_rfl hs rfl ?_
    intro i hi
    rw [hw i hi]
    exact ⟨(he i hi).1,(he i hi).2.2⟩
  apply (measureReal_mono (show M.pattern T s ⊆ ⋂ i ∈ s, M.hit i from inter_subset_left)).trans
  rw [M.all,←mul_pow,←prod_const]
  exact prod_le_prod (fun _ _ => measureReal_nonneg)
    fun i hi => (hw i (hs hi)).le.trans (he i (hs hi)).2.1

variable {I : Type*} (w : Finset I) (j : I → ℕ)

/-- Take w to be the finite output of filtering the catalogue by
Interface.accepts and positive paid entry support. -/
def minimum (hw : w.Nonempty) := (w.image j).min' (hw.image _)

theorem least (hw : w.Nonempty) :
    (∃ i ∈ w, j i = minimum w j hw) ∧ ∀ i ∈ w, minimum w j hw ≤ j i :=
  ⟨mem_image.mp (min'_mem _ _),fun _ hi => min'_le _ _ (mem_image_of_mem j hi)⟩

theorem limits (hw : w.Nonempty) {D : ℕ} (hp : ∀ i ∈ w, 1 ≤ j i)
    (hc : ∃ i ∈ w, j i ≤ D) : minimum w j hw ∈ Set.Icc 1 D := by
  obtain ⟨⟨a,ha,he⟩,hh⟩ := least w j hw
  obtain ⟨i,hi,hu⟩ := hc
  exact ⟨(hp a ha).trans_eq he,(hh i hi).trans hu⟩

/-- Per-layout constants absorb type, support, guards and the
m prescribed services. They may be quite different across layouts. -/
theorem price (hw : w.Nonempty) {Z : ℝ}
    (c C : I → ℝ) (hc : ∀ i ∈ w, 0 < c i) (hC : ∀ i ∈ w, 0 < C i) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ x z : ℝ, 0 ≤ x → z ∈ Set.Ioc (0:ℝ) Z →
      ∀ p : I → ℝ, (∀ i ∈ w, p i ∈ Set.Icc (c i*(x*z^(j i))) (C i*(x*z^(j i)))) →
      ∑ i ∈ w, p i ∈ Set.Icc (b * (x*z^minimum w j hw)) (B * (x*z^minimum w j hw)) := by
  obtain ⟨⟨a,ha,he⟩,hh⟩ := least w j hw
  let A (i : I) := C i * (max 1 Z)^(j i - minimum w j hw)
  have ht : 0 < max 1 Z := lt_max_of_lt_left one_pos
  refine ⟨c a,∑ i ∈ w, A i,hc _ ha,sum_pos (fun i hi =>
    mul_pos (hC i hi) (pow_pos ht _)) hw,fun x z hx hz p hp => ?_⟩
  have hz' := hz.1
  constructor
  · rw [←he]
    exact (hp a ha).1.trans (single_le_sum (f:=p) (fun i hi =>
      (mul_nonneg (hc i hi).le (by positivity)).trans (hp i hi).1) ha)
  rw [sum_mul]
  refine sum_le_sum fun i hi => (hp i hi).2.trans ?_
  have h : z^(j i - minimum w j hw) ≤ (max 1 Z)^(j i - minimum w j hw) :=
    pow_le_pow_left₀ hz'.le (hz.2.trans (le_max_right ..)) _
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hC i hi).le)
    (show 0 ≤ x*z^minimum w j hw by positivity)
  refine le_trans (le_of_eq ?_) h'
  rw [mul_assoc,mul_left_comm (z^_) x,←pow_add,Nat.sub_add_cancel (hh i hi)]

theorem shared (d j : ℕ) (x : ℝ) : x^2*x^d*x^j = x^(d+2+j) := by
  rw [←pow_add,←pow_add,Nat.add_comm 2]

end RenewableSelfRevision.Ensemble.Dilution
