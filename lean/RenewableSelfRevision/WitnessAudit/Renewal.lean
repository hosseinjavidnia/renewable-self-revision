import RenewableSelfRevision.WitnessAudit.Blocking
import RenewableSelfRevision.WitnessAudit.Generator
import RenewableSelfRevision.WitnessAudit.Occupation
noncomputable section
namespace RenewableSelfRevision.WitnessAudit
open MeasureTheory Filter Finset
open scoped Fin.CommRing Fin.NatCast
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem further (f : Phase → ℕ) (i : Phase) (n k : ℕ) :
    count f i (n+k) = count f i n + count f (i+(n:Phase)) k := by
  unfold count
  rw [sum_range_add]
  simp only [Nat.cast_add,add_assoc]

theorem returns (i : Phase) (k : ℕ) :
    count change i (6*k) = 2*k ∧ count refill i (6*k) = 2*k ∧
    count waste i (6*k) = 8*k ∧ i+((6*k:ℕ):Phase) = i := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.mul_succ 6, further,further,further,Nat.cast_add,←add_assoc,ih.2.2.2]
    have he := six (i+((6*k:ℕ):Phase))
    rw [ih.2.2.2] at he
    rw [Nat.mul_succ 2,Nat.mul_succ 8,he.2.1,he.2.2.1,he.2.2.2,ih.1,ih.2.1,ih.2.2.1]
    exact ⟨rfl,rfl,rfl,he.1⟩

theorem renewable {ε r : ℝ} (he : 0 < ε) (hr : 0 < r)
    (A : Ω → ℝ → ℝ) (ha : ∀ w t, 0 ≤ t → ε*t ≤ A w t)
    (N : Ω → ℝ → ℕ) (hu : ∀ᵐ w ∂μ, Monotone (N w))
    (hm : ∀ n : ℕ, Measurable (fun w => N w ((n:ℝ)^2)))
    (h : ∀ n i : ℕ, μ.real {w | N w ((n:ℝ)^2)=i} = Predictor.poisson ((n:ℝ)^2) i) :
    ∀ᵐ w ∂μ, ∀ i : Phase, ∀ k : ℕ, ∀ᶠ t : ℝ in atTop,
      2*k ≤ count change i (N w (r*A w t)) ∧ 2*k ≤ count refill i (N w (r*A w t)) ∧
      8*k ≤ count waste i (N w (r*A w t)) := by
  filter_upwards [infinitely he hr A ha N hu hm h] with w hw
  intro i k
  filter_upwards [hw.eventually (eventually_ge_atTop (6*k))] with t ht
  change 6*k ≤ N w (r*A w t) at ht
  obtain ⟨u,he'⟩ := Nat.exists_eq_add_of_le ht
  have hh := returns i k
  rw [he',further,further,further,hh.1,hh.2.1,hh.2.2.1]
  exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
end RenewableSelfRevision.WitnessAudit
