import RenewableSelfRevision.Hardware.Mixture
import RenewableSelfRevision.Hardware.Commission

open Real Set MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- A common probability space for each fixed array size. M counts
nonempty independent incident streams. 'minimal' encodes the endpoint
pattern. 'extra' permits every history with i+1 or more impacts. -/
structure ArrayLaw (Ω J : Type*) [MeasurableSpace Ω] (m i n : ℕ) (x : ℝ) where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  M : Marks J μ
  region : Fin n → Finset J
  size : ∀ j, (region j).card ≤ m
  apart : ∀ j k, j ≠ k → Disjoint (region j) (region k)
  flux : ∀ j k, k ∈ region j → μ.real (M.hit k) ≤ x
  minimal : Fin n → Set Ω
  extra : Fin n → Set Ω
  event : Fin n → Set Ω
  meas : ∀ j, MeasurableSet (event j)
  needed : ∀ j, event j ⊆ M.needed (region j) i
  cases : ∀ j, event j ⊆ minimal j ∪ extra j
  tail : ∀ j, μ.real (extra j) ≤ ∑' k, RenewableSelfRevision.Predictor.poisson (m*x) (k+(i+1))

namespace ArrayLaw
attribute [instance] prob
variable {Ω J : Type*} [MeasurableSpace Ω] {m i n : ℕ} {x : ℝ}
    (A : ArrayLaw Ω J m i n x)

def P := A.μ.real (⋃ j, A.event j)
def Z := mean A.μ A.event
def Q := mean A.μ A.minimal

theorem data (hx : 0 ≤ x) {a : ℝ}
    (ha : ∀ j, a*A.μ.real (A.minimal j) ≤ A.μ.real (A.event j)) :
    let t := (n:ℝ)*x^i
    let B := (m.choose i:ℝ)*t
    A.P ∈ Icc (0:ℝ) 1 ∧ a*A.Q ≤ A.Z ∧
    A.Z ≤ A.Q + n*(m*x)^(i+1)/(i+1).factorial ∧
    A.Z ≤ B ∧ A.Z^2 ≤ A.P*(A.Z+B^2) ∧ A.P ≤ A.Z := by
  intro t B
  obtain ⟨hl,hh,hu⟩ := incident A.event A.M A.region hx A.apart A.size A.flux A.needed A.meas
  rw [Fintype.card_fin] at hl hh
  rw [←mul_pow] at hh
  refine ⟨⟨measureReal_nonneg,measureReal_le_one⟩,?_,?_,hl,hh,(le_min_iff.mp hu).2⟩
  · rw [Q,mean,mul_sum]
    exact sum_le_sum fun j _ => ha j
  apply (sum_le_sum (s:=univ) (fun j _ => (measureReal_mono (A.cases j)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ((A.tail j).trans
      (factorial_bound (by positivity) (i+1))))))).trans_eq
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,←mul_div_assoc];rfl

theorem law (hx : 0 < x) (hn : 0 < n) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < C)
    (hp : ∀ j, b*x^i ≤ A.μ.real (A.minimal j))
    (hl : ∀ j, a*A.μ.real (A.minimal j) ≤ A.μ.real (A.event j))
    (hu : ∀ j, A.μ.real (A.event j) ≤ C*x^i) :
    let t := (n:ℝ)*x^i
    (a*b)^2/(C+(m.choose i:ℝ)^2)*min 1 t ≤ A.P ∧ A.P ≤ min 1 (C*t) := by
  have he : ∀ j, A.μ.real (A.event j) ∈ Icc (a*b*x^i) (C*x^i) := by
    intro j
    rw [mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left (hp j) ha.le).trans (hl j),hu j⟩
  have hz := (A.data hx.le hl).2.2.2.2.1
  rw [mul_pow] at hz
  simpa only [Fintype.card_fin] using each A.event (D:=(m.choose i:ℝ))
    (by simpa using hn) hx (mul_pos ha hb) hc he (by simpa only [Fintype.card_fin] using hz)

theorem critical {u a : ℝ} (hi : 0 < i) (hu : 0 < u) (ha : 0 < a)
    (F : ∀ n : ℕ, ArrayLaw Ω J m i n (u*(n:ℝ)^(-(1/(i:ℝ)))))
    (h : ∀ᶠ n in atTop, ∀ j, a*(F n).μ.real ((F n).minimal j) ≤ (F n).μ.real ((F n).event j)) :
    0 < liminf (fun n => (F n).P) atTop ↔ 0 < liminf (fun n => (F n).Q) atTop := by
  let d := (m.choose i:ℝ)*u^i
  refine critical_test (P:=fun n => (F n).P) (Q:=fun n => (F n).Q) (Z:=fun n => (F n).Z) ha (show 0 < d+1 by unfold d; positivity)
    (remainder hi m u) (Eventually.of_forall (fun n => by unfold Q mean; exact sum_nonneg fun _ _ => measureReal_nonneg)) ?_
  filter_upwards [h,eventually_gt_atTop 0] with n hh hn
  have he := (F n).data (by positivity) hh
  rw [Scale.exponent hi hn] at he
  obtain ⟨hp,hq,hl,hb,hm,hu⟩ := he
  refine ⟨hp,hq,hl,hb.trans (le_add_of_nonneg_right zero_le_one),hm.trans ?_,hu⟩
  apply mul_le_mul_of_nonneg_left _ hp.1
  exact add_le_add_left (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2) _

end ArrayLaw
end RenewableSelfRevision.Hardware
