import RenewableSelfRevision.Counting.Observed
import RenewableSelfRevision.Counting.Rates
import RenewableSelfRevision.Sparse.Readiness

/-! Conditional single-test and uninterrupted retention scores, with
the absolute denominator calculated on the same history. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure Ω} {k : Kernel S S} {X : ℕ → Ω → S} {alive : ℕ → Set Ω}
open Matrix Renewal
variable [Fintype S] [MeasurableSingletonClass S] {M : Matrix S S ℝ} {u : S → ℝ}
variable {D : Set S}

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem full_mass (n : ℕ) :
    Sparse.survival M u n = finish u (M ^ n) := by
  rw [Sparse.survival,dotProduct_mulVec]
  simp [dotProduct,finish]

theorem projected_atoms {ν : Measure S} {d : S → ℝ}
    (hν : ∀ i, ν {i} = ENNReal.ofReal (d i)) (i : S) :
    ν.restrict D {i} = ENNReal.ofReal ((d ᵥ* Sparse.projection D) i) := by
  rw [Measure.restrict_apply (measurableSet_singleton i),Sparse.projection,vecMul_diagonal]
  by_cases hi : i ∈ D
  · rw [inter_eq_self_of_subset_left (singleton_subset_iff.mpr hi),hν]
    simp [hi]
  · have he : ({i} : Set S) ∩ D = ∅ := by ext j; simp; grind
    simp [he,hi]

theorem projected_flow (ν : Measure S)
    (hν : ∀ i, ν {i} = ENNReal.ofReal (u i))
    (hk : ∀ i j, k i {j} = ENNReal.ofReal (M i j)) (hu : 0 ≤ u) (hm : ∀ i j, 0 ≤ M i j)
    (D : Set S) (n : ℕ) (i : S) :
    held (fun _ => k) (fun _ => D) ν n {i} =
      ENNReal.ofReal (((u ᵥ* Sparse.projection D) ᵥ* (M * Sparse.projection D)^n) i) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,vecMul_one,held,projected_atoms hν]
  | succ n ih =>
    let P := Sparse.projection D
    let r := (u ᵥ* P) ᵥ* (M * P)^n
    have hu' : 0 ≤ u ᵥ* P := by
      rw [show P = Sparse.projection D from rfl,← Sparse.projection_keep]
      exact Sparse.keep_nn D hu
    have hm' (x y) : 0 ≤ (M * P) x y := by
      rw [show P = Sparse.projection D from rfl,Sparse.projection,mul_diagonal]
      split
      · simpa using hm x y
      simp
    have hr : ∀ j, 0 ≤ r j := vec_nn _ _ hm' hu' n
    rw [held,pow_succ,← vecMul_vecMul,← vecMul_vecMul]
    apply projected_atoms
    intro j
    rw [Measure.bind_apply (measurableSet_singleton _) k.measurable.aemeasurable,lintegral_fintype]
    change _ = ENNReal.ofReal ((r ᵥ* M) j)
    rw [vecMul,dotProduct,ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hr x) (hm x j))]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ih,hk,ENNReal.ofReal_mul (hr x),mul_comm]

theorem measure_row {ν : Measure S} {d : S → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hν : ∀ i, ν {i} = ENNReal.ofReal (d i))
    (c : S → ℝ) (hc : 0 ≤ c) :
    (∫⁻ i, ENNReal.ofReal (c i) ∂ν) = ENNReal.ofReal (d ⬝ᵥ c) := by
  rw [lintegral_fintype,dotProduct,ENNReal.ofReal_sum_of_nonneg
    (fun x _ => mul_nonneg (hd x) (hc x))]
  exact Finset.sum_congr rfl fun i _ => by rw [hν,ENNReal.ofReal_mul (hd i),mul_comm]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem projected_nonneg (hu : 0 ≤ u) (hm : ∀ i j, 0 ≤ M i j) (D : Set S) (n : ℕ) :
    0 ≤ (u ᵥ* Sparse.projection D) ᵥ* (M * Sparse.projection D)^n := by
  refine vec_nn _ _ ?_ ?_ n
  · intro x y
    rw [Sparse.projection,mul_diagonal]
    split
    · simpa using hm x y
    simp
  rw [← Sparse.projection_keep]
  exact Sparse.keep_nn D hu

def conditional (μ : Measure Ω) (T F : Set Ω) : Option ℝ :=
  if 0 < (μ F).toReal then some ((μ (T ∩ F)).toReal / (μ F).toReal) else none

variable (h : Observed μ X alive k M u)
include h
theorem denominator (n : ℕ) :
    (μ (alive n)).toReal = Sparse.survival M u n := by
  have hn := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    mul_nonneg (h.pos i) (tail_nonneg h.nn n i)
  rw [h.finite,full_mass,finish_mass,mass,ENNReal.toReal_ofReal hn]

theorem no_service (n : ℕ) (hz : Sparse.survival M u n = 0) (E : Set Ω) :
    conditional μ E (alive n) = none := by
  rw [conditional,denominator h,hz,if_neg (lt_irrefl _)]

theorem present (n : ℕ) (hp : 0 < Sparse.survival M u n) (c : S → ℝ) (hc : 0 ≤ c)
    (E : Set Ω) (ht : μ (E ∩ alive n) = ∫⁻ ω in alive n, ENNReal.ofReal (c (X n ω)) ∂μ) :
    conditional μ E (alive n) = some (u ⬝ᵥ (M^n *ᵥ c) / Sparse.survival M u n) := by
  have he := one_date h.start n (c:=fun i => ENNReal.ofReal (c i))
    (measurable_of_countable _) ht
  have hr := vec_nn _ _ h.nn h.pos n
  rw [conditional,denominator h,if_pos hp,he,measure_row hr (atom_step h.nn h.pos h.atom h.init n) c hc,
    dotProduct_mulVec,dotProduct,ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hc i))]

theorem uninterrupted (hc : Checked μ (fun _ => k) X alive (fun _ => D)) (n : ℕ)
    (hp : 0 < Sparse.survival M u n) :
    conditional μ (kept X (fun _ => D) n) (alive n) = some (Sparse.readiness D M u n) := by
  have he := projected_flow _ h.init h.atom h.pos h.nn D n
  have hr := projected_nonneg h.pos h.nn D n
  have hn := measure_row hr he 1 (by intro i; simp)
  have hv := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    mul_nonneg (hr i) (show (0:ℝ) ≤ (1 : S → ℝ) i from zero_le_one)
  simp only [Pi.one_apply,ENNReal.ofReal_one,lintegral_const,one_mul] at hn
  rw [conditional,denominator h,if_pos hp,inter_comm,hc.all_dates,hn,
    Sparse.readiness,dotProduct_mulVec,dotProduct,ENNReal.toReal_ofReal hv]

end RenewableSelfRevision.Counting
