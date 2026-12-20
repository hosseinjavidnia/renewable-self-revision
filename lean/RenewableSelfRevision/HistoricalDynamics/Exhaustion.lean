import RenewableSelfRevision.HistoricalDynamics.Visit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Set Filter Topology MeasureTheory
open scoped ENNReal

theorem exhaust {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {A : ℕ → Set X} (ha : ∀ i, MeasurableSet (A i)) (hm : Monotone A)
    {t : X → ℝ≥0∞} (ht : Measurable t) :
    (∫⁻ x in ⋃ i, A i, t x ∂ν) = ⨆ i, ∫⁻ x in A i, t x ∂ν := by
  simp_rw [← lintegral_indicator (MeasurableSet.iUnion ha), ← lintegral_indicator (ha _)]
  rw [← lintegral_iSup (fun i => ht.indicator (ha i))
    (show Monotone (fun i => (A i).indicator t) from
      fun _ _ hle => Set.indicator_le_indicator_of_subset (hm hle) (fun _ => zero_le _))]
  refine lintegral_congr (fun x => ?_)
  by_cases hx : x ∈ ⋃ i, A i
  · rw [indicator_of_mem hx]
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine le_antisymm ?_ (iSup_le (fun j => ?_))
    · exact le_iSup_of_le i (by rw [indicator_of_mem hi])
    · by_cases hj : x ∈ A j <;> simp [hj]
  · have hn : ∀ i, x ∉ A i := fun i h => hx (mem_iUnion_of_mem i h)
    simp [hx,hn]

def simplex : ℕ → ℝ → ℝ
  | 0,_ => 1
  | n+1,T => ∫ s in (0:ℝ)..T, simplex n s

theorem simplexVolume (n : ℕ) (T : ℝ) : simplex n T = T^n / n.factorial := by
  induction n generalizing T with
  | zero => simp [simplex]
  | succ n ih =>
    simp_rw [simplex, ih, intervalIntegral.integral_div,integral_pow]
    rw [Nat.factorial_succ]
    simp [div_eq_mul_inv] 
    ring

theorem cut {X : Type*} (R : X → X → Prop) (C : Set X)
    (h : ∀ i ∈ C, ∀ j, R i j → j ∈ C)
    (x : X) (hx : x ∈ C) (y : X) (hr : Relation.ReflTransGen R x y) : y ∈ C := by
  induction hr with
  | refl => exact hx
  | tail _ hy ih => exact h _ ih _ hy

theorem escape {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    {p : ℕ → ℝ} (h0 : p 0 = 1) (hp : ∀ i, p i ∈ Icc (0:ℝ) (r^i))
    (hd : ∀ n, (1+r)*p (n+1) = p (n+2) + r*p n) (n : ℕ) : p n = r^n := by
  have ht : Tendsto p atTop (𝓝 0) := squeeze_zero (fun i => (hp i).1) (fun i => (hp i).2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hu)
  have hc : ∀ i, p (i+1) - r*p i = p 1 - r*p 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => linarith [hd i]
  have hz : p 1-r*p 0 = 0 := by
    have hh : Tendsto (fun n => p (n+1) - r*p n) atTop (𝓝 0) := by
      simpa using (ht.comp (tendsto_add_atTop_nat 1)).sub (ht.const_mul r)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (hc n).symm)) hh
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ,← ih]; linarith [hc n]

theorem noSafe {C : Set ℕ} (h : ∀ i ∈ C, 0 < i)
    (down : ∀ i, i+1 ∈ C → i ∈ C) : C = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro i
  induction i with
  | zero => exact fun hh => lt_irrefl _ (h _ hh)
  | succ i ih => exact fun hh => ih (down i hh)

end RenewableSelfRevision.HistoricalDynamics
