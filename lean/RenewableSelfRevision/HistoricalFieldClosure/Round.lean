import RenewableSelfRevision.HistoricalFieldClosure.FieldFeller
import Mathlib.Probability.Process.Filtration

/-! Upper grid approximation at an arbitrary finite random time. The intersected
past-event condition permits stopping on the finite part of an infinite time. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
namespace Stopping
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}

def index (n : ℕ) (t : ℝ) := ⌈t * ((n:ℝ)+1)⌉₊
def atGrid (n k : ℕ) : ℝ := k / ((n:ℝ)+1)
def upper (n : ℕ) (t : ℝ) := atGrid n (index n t)

theorem index_le (n k : ℕ) (t : ℝ) : index n t ≤ k ↔ t ≤ atGrid n k := by
  rw [index,Nat.ceil_le,atGrid,le_div_iff₀ (by positivity)]

theorem upper_right {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    Tendsto (fun n => upper n t + u) atTop (𝓝[≥] (t+u)) := by
  have he (n) : t ≤ upper n t := (index_le _ _ _).mp le_rfl
  have hu (n : ℕ) : upper n t ≤ t + 1/((n:ℝ)+1) := by
    rw [upper,atGrid,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (mul_nonneg ht (by positivity))).le
  have hz : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have he' : Tendsto (fun n => upper n t) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hz.const_add t) he hu
  exact tendsto_nhdsWithin_iff.mpr ⟨he'.add_const u,
    Eventually.of_forall fun n => add_le_add_right (he n) u⟩

@[fun_prop] theorem upper_meas (n : ℕ) : Measurable (upper n) :=
  (measurable_of_countable (atGrid n)).comp (show Measurable (index n) by
    exact (show Monotone (index n) from fun _ _ h =>
      Nat.ceil_mono (mul_le_mul_of_nonneg_right h (by positivity))).measurable)

def AtTime (ℱ : Filtration ℝ mΩ) (τ : Ω → ℝ) (A : Set Ω) :=
  ∀ t : ℝ, 0 ≤ t → MeasurableSet[ℱ t] (A ∩ {ω | τ ω ≤ t})

def part (τ : Ω → ℝ) (A : Set Ω) (n k : ℕ) := A ∩ {ω | index n (τ ω) = k}

omit mΩ in
theorem partition (τ : Ω → ℝ) (A : Set Ω) (n : ℕ) : ⋃ k, part τ A n k = A := by
  ext ω
  simp [part]

omit mΩ in
theorem disjoint (τ : Ω → ℝ) (A : Set Ω) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (part τ A n)) := by
  intro i j h
  exact Set.disjoint_left.mpr fun _ hu hv => h (hu.2.symm.trans hv.2)

theorem part_at {τ : Ω → ℝ} {A : Set Ω} (h : AtTime ℱ τ A) (n k : ℕ) :
    MeasurableSet[ℱ (atGrid n k)] (part τ A n k) := by
  have he (k) : MeasurableSet[ℱ (atGrid n k)] (A ∩ {ω | index n (τ ω) ≤ k}) := by
    simp_rw [index_le]
    exact h _ (by unfold atGrid; positivity)
  cases k with
  | zero => simpa [part] using he 0
  | succ k =>
    have e : part τ A n (k+1) = (A ∩ {ω | index n (τ ω) ≤ k+1}) \
        (A ∩ {ω | index n (τ ω) ≤ k}) := by
      ext ω
      simp only [part,mem_inter_iff,mem_setOf_eq,mem_diff]
      by_cases hw : ω ∈ A <;> simp [hw]; omega
    rw [e]
    have hm : atGrid n k ≤ atGrid n (k+1) := by unfold atGrid;gcongr;omega
    exact (he _).diff (ℱ.mono hm _ (he k))

end Stopping
end RenewableSelfRevision.HistoricalFieldClosure
