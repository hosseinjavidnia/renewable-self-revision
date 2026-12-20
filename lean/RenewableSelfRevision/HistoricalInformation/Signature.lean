import RenewableSelfRevision.HistoricalInformation.Forecast

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

variable {X J : Type*}

structure Contrast (X : Type*) where
  d : X → X → ℝ
  nn : ∀ x y,0 ≤ d x y
  self : ∀ x,d x x = 0
  swap : ∀ x y,d x y = d y x
  triangle : ∀ x y z,d x z ≤ d x y + d y z

def observation {O V : Type*} [MeasurableSpace O] [PseudoMetricSpace V]
    (P : X → Measure O) [∀ x,IsProbabilityMeasure (P x)] (L : X → V) :
    Contrast X where
  d x y := tv (P x) (P y)+dist (L x) (L y)
  nn _ _ := add_nonneg (tv_range _ _).1 dist_nonneg
  self x := by rw [tv_eq_zero.mpr rfl,dist_self,add_zero]
  swap x y := by rw [le_antisymm (tv_swap (P x) (P y)) (tv_swap _ _),dist_comm]
  triangle x y z := by linarith [tv_triangle (P x) (P y) (P z),dist_triangle (L x) (L y) (L z)]

def sat (d : Contrast X) (x y : X) := min 1 (d.d x y)
theorem sat_bounds (d : Contrast X) (x y : X) : sat d x y ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (d.nn _ _),min_le_left _ _⟩

theorem sat_triangle (d : Contrast X) (x y z : X) :
    sat d x z ≤ sat d x y + sat d y z := by
  unfold sat
  rcases le_total 1 (d.d x y) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (sat_bounds d y z).1)
  rw [min_eq_right h]
  rcases le_total 1 (d.d y z) with h'|h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (d.nn x y))
  rw [min_eq_right h']
  exact (min_le_right _ _).trans (d.triangle x y z)

variable [Nonempty J]

def peak (D : J → Contrast X) (x y : X) := ⨆ j,sat (D j) x y
omit [Nonempty J] in
theorem le_peak (D : J → Contrast X) (x y : X) (j : J) : sat (D j) x y ≤ peak D x y :=
  le_ciSup (show BddAbove (range (fun i => sat (D i) x y)) from
    ⟨1,forall_mem_range.mpr fun i => (sat_bounds (D i) x y).2⟩) j

def highest (D : J → Contrast X) : Contrast X where
  d := peak D
  nn x y := (sat_bounds _ _ _).1.trans (le_peak D x y (Classical.arbitrary J))
  self x := by simp [peak,sat,Contrast.self]
  swap x y := by simp only [peak,sat,fun j => (D j).swap x y]
  triangle x y z := ciSup_le fun j => (sat_triangle (D j) x y z).trans
    (add_le_add (le_peak D _ _ j) (le_peak D _ _ j))

theorem highest_le (D : J → Contrast X) (x y : X) : (highest D).d x y ≤ 1 :=
  ciSup_le fun _ => (sat_bounds _ _ _).2

def coefficient (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)
theorem coefficient_pos (n : ℕ) : 0 < coefficient n := by unfold coefficient;positivity

theorem coefficient_sum : HasSum coefficient 1 := by
  have hh := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_right (1/2)
  rw [show ((1:ℝ)-1/2)⁻¹*(1/2)=1 by norm_num] at hh
  exact hh.congr_fun (fun i => (pow_succ _ _).symm)

theorem weighted_sum : HasSum (fun n : ℕ => coefficient n*((n:ℝ)+1)) 2 := by
  have he (m : ℕ) :
      ∑ n ∈ Finset.range m,coefficient n*((n:ℝ)+1) =
      2-((m:ℝ)+2)*(1/2)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih,coefficient,pow_succ,Nat.cast_succ];ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (coefficient_pos n).le
    (by positivity)) _).mpr ?_
  simp_rw [he,add_mul]
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 1 (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub (ht.add (hh.const_mul 2))

variable {I : ℕ → Type*} [∀ n,Nonempty (I n)] (D : ∀ n,I n → Contrast X)
def summand (x y : X) (n : ℕ) := coefficient n*(highest (D n)).d x y

theorem sums (x y : X) : Summable (summand D x y) :=
  .of_nonneg_of_le (fun n => mul_nonneg (coefficient_pos n).le ((highest (D n)).nn x y))
    (fun n => mul_le_of_le_one_right (coefficient_pos n).le (highest_le (D n) x y))
    coefficient_sum.summable

def signature : Contrast X where
  d x y := ∑' n,summand D x y n
  nn x y := tsum_nonneg fun n => mul_nonneg (coefficient_pos n).le ((highest (D n)).nn x y)
  self x := by simp [summand,Contrast.self]
  swap x y := by simp only [summand,fun n => (highest (D n)).swap x y]
  triangle x y z := by
    rw [←(sums D x y).tsum_add (sums D y z)]
    refine (sums D x z).tsum_le_tsum (fun n => ?_) ((sums D x y).add (sums D y z))
    unfold summand
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left ((highest (D n)).triangle x y z) (coefficient_pos n).le

theorem diameter (x y : X) : (signature D).d x y ≤ 1 :=
  ((sums D x y).tsum_le_tsum (fun n => mul_le_of_le_one_right (coefficient_pos n).le
    (highest_le (D n) x y)) coefficient_sum.summable).trans_eq coefficient_sum.tsum_eq

theorem linear {x y : X} {r : ℝ} (h : ∀ n j,(D n j).d x y ≤ ((n:ℝ)+1)*r) :
    (signature D).d x y ≤ 2*r := by
  have hh := weighted_sum.mul_right r
  refine ((sums D x y).tsum_le_tsum (fun n => ?_) hh.summable).trans_eq hh.tsum_eq
  unfold summand
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ciSup_le fun j =>
    (min_le_right _ _).trans (h n j)) (coefficient_pos n).le

theorem one {x y : X} (h : ∀ n,∃ j,1 ≤ (D n j).d x y) :
    (signature D).d x y = 1 := by
  have hh : summand D x y = coefficient := by
    ext n
    obtain ⟨j,hj⟩ := h n
    have hu := le_peak (D n) x y j
    rw [sat,min_eq_left hj] at hu
    rw [summand,le_antisymm (highest_le (D n) x y) hu,mul_one]
  change ∑' n,summand D x y n = 1
  rw [hh,coefficient_sum.tsum_eq]

end RenewableSelfRevision.HistoricalInformation
