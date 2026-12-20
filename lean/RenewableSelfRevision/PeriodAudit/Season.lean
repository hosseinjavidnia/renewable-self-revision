import RenewableSelfRevision.PeriodAudit.Maps
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

structure Season where
  a : Driver
  b : Driver
  H : ℝ
  ha : a.positive
  hb : b.positive
  hh : 0 < H

theorem Driver.continuous (d : Driver) : Continuous d.time := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [time] <;> fun_prop

namespace Season
variable (d : Season)
def T := 2*d.H
def turn : M := d.b.time d.H * d.a.time d.H
def run (s : ℝ) : M :=
  if s ≤ d.H then d.a.time s else d.b.time (s-d.H) * d.a.time d.H
theorem duration : 0 < d.T := mul_pos (by norm_num) d.hh
theorem first : d.run 0 = 1 := by rw [run,if_pos d.hh.le,Driver.start]
theorem last : d.run d.T = d.turn := by
  rw [run,if_neg (by unfold T; linarith [d.hh]),show d.T-d.H=d.H by unfold T; ring,turn]
theorem continuous : Continuous d.run := by
  exact d.a.continuous.if_le
    ((d.b.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const)
    continuous_id continuous_const (fun x hx => by
      change x = d.H at hx
      simp [hx,Driver.start])
theorem edge : strict d.turn :=
  (Driver.interior d.hb d.hh).mul (Driver.interior d.ha d.hh)
theorem kernel {s : ℝ} (hs : 0 ≤ s) : regular (d.run s) := by
  rw [run]
  split
  · exact Driver.regular_time (Driver.allowed d.ha) hs
  rename_i h
  exact (Driver.regular_time (Driver.allowed d.hb) (sub_nonneg.mpr (le_of_not_ge h))).mul
    (Driver.regular_time (Driver.allowed d.ha) d.hh.le)

def linear (x : V) (s : ℝ) := d.run s *ᵥ x
theorem line (x : V) (i : Fin 2) : Continuous (fun s => d.linear x s i) := by
  have := d.continuous
  simp only [linear,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  fun_prop
theorem plus {x : V} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    0 ≤ d.linear x s i :=
  Finset.sum_nonneg (s:=Finset.univ) fun j _ => mul_nonneg ((d.kernel hs).1 i j) (hx j)
theorem above {x : V} (hx : ∀ i, 0 < x i) {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    0 < d.linear x s i := by
  apply lt_of_lt_of_le (mul_pos ((d.kernel hs).2.1 i) (hx i))
  exact Finset.single_le_sum (f:=fun j => d.run s i j * x j)
    (fun j _ => mul_nonneg ((d.kernel hs).1 i j) (hx j).le) (Finset.mem_univ _)

theorem flow (x : V) (s : ℝ) (i : Fin 2) (hs : s ≠ d.H) :
    HasDerivAt (fun t => d.linear x t i)
      (((if s ≤ d.H then d.a else d.b).gen *ᵥ d.linear x s) i) s := by
  rcases hs.lt_or_gt with h|h
  · rw [if_pos h.le]
    have he : d.linear x s = d.a.time s *ᵥ x := by rw [linear,run,if_pos h.le]
    rw [he]
    refine (Driver.evolution (Driver.allowed d.ha) x s i).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with t ht
    rw [linear,run,if_pos (le_of_lt ht)]
  rw [if_neg h.not_ge]
  have he : d.linear x s = d.b.time (s-d.H) *ᵥ d.a.time d.H *ᵥ x := by
    rw [linear,run,if_neg h.not_ge,mulVec_mulVec]
  rw [he]
  have hh := (Driver.evolution (Driver.allowed d.hb) (d.a.time d.H *ᵥ x) (s-d.H) i).comp s
    ((hasDerivAt_id' s).sub_const d.H)
  rw [mul_one] at hh
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with t ht
  simp only [Function.comp_apply,linear,run,if_neg (not_le_of_gt ht),mulVec_mulVec]
end Season

end RenewableSelfRevision.PeriodAudit
