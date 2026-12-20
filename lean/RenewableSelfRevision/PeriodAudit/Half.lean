import RenewableSelfRevision.HistoricalFormation.ModeSolution
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

abbrev V := Fin 2 → ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
structure Driver where
  k : ℝ
  h : ℝ
  p : ℝ
  q : ℝ

namespace Driver
variable (d : Driver)
def rad := √(d.h^2 + d.p*d.q)
def permitted := 0 ≤ d.p ∧ 0 ≤ d.q ∧ 0 < d.rad
def positive := 0 < d.p ∧ 0 < d.q
def gen : M := !![d.k+d.h, d.q; d.p, d.k-d.h]
def time (t : ℝ) : M :=
  exp (d.k*t) • !![cosh (d.rad*t) + d.h/d.rad*sinh (d.rad*t),d.q/d.rad*sinh (d.rad*t);
    d.p/d.rad*sinh (d.rad*t),cosh (d.rad*t)-d.h/d.rad*sinh (d.rad*t)]

variable {d}
theorem allowed (h : d.positive) : d.permitted :=
  ⟨h.1.le,h.2.le,sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.1 h.2))⟩
theorem rad_sq (h : d.permitted) : d.rad^2=d.h^2+d.q*d.p := by
  rw [mul_comm d.q,rad,sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg h.1 h.2.1))]

theorem start (d : Driver) : d.time 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [time]

theorem row0 (d : Driver) (x : V) :
    (fun s => (d.time s *ᵥ x) 0) = coordinate d.k d.h d.q d.rad (x 0) (x 1) := by
  funext t
  simp [mulVec,dotProduct,Fin.sum_univ_two,time,coordinate,div_eq_mul_inv]
  ring

theorem row1 (d : Driver) (x : V) :
    (fun s => (d.time s *ᵥ x) 1) = coordinate d.k (-d.h) d.p d.rad (x 1) (x 0) := by
  funext t
  simp [mulVec,dotProduct,Fin.sum_univ_two,time,coordinate,div_eq_mul_inv]
  ring

theorem evolution (h : d.permitted) (x : V) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => (d.time s *ᵥ x) i) ((d.gen *ᵥ d.time t *ᵥ x) i) t := by
  have ha := congrFun (d.row0 x) t
  have hb := congrFun (d.row1 x) t
  have hh (j : Fin 2) : (d.gen *ᵥ d.time t *ᵥ x) j =
      d.gen j 0 * (d.time t *ᵥ x) 0 + d.gen j 1 * (d.time t *ᵥ x) 1 := by rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [hh,ha,hb]
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rw [row0]
    exact halfFlow d.k _ _ t h.2.2 (rad_sq h)
  · rw [row1]
    rw [add_comm]
    simp [gen,sub_eq_add_neg]
    simpa only [neg_neg] using halfFlow (h:= -d.h) (q:=d.p) (p:=d.q) d.k (x 1) (x 0) t h.2.2
      (by rw [neg_sq,mul_comm d.p,rad_sq h])
end Driver

end RenewableSelfRevision.PeriodAudit
