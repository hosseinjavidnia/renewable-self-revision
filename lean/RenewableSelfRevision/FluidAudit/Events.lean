import RenewableSelfRevision.FluidAudit.Measurable
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open PeriodAudit Matrix
def move : Fin 6 → V := ![![1,0],![0,1],![-1,0],![0,-1],![-1,1],![1,-1]]
def rate (a b d p q β : ℝ) (x : V) : Fin 6 → ℝ :=
  ![a*x 0,b*x 1,(d+β*(x 0+x 1))*x 0,(d+β*(x 0+x 1))*x 1,p*x 0,q*x 1]

def make (a b d p q : ℝ) : Driver :=
  ⟨(a-d-p+(b-d-q))/2,(a-d-p-(b-d-q))/2,p,q⟩
def field (D : Driver) (β : ℝ) (x : V) : V :=
  fun i => (D.gen *ᵥ x) i - β*(x 0+x 1)*x i

theorem signs (a b d p q β : ℝ) (x : V) :
    (∑ i, rate a b d p q β x i • move i) = field (make a b d p q) β x := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_succ,move,rate,field,make,Driver.gen,mulVec,dotProduct] <;> ring

theorem counts (a b d p q β : ℝ) (x : V) {n : ℕ} (hn : 0 < n) :
    rate a b d p q (β/n) ((n:ℝ) • x) = (n:ℝ) • rate a b d p q β x := by
  ext i
  fin_cases i <;> simp [rate] <;> first | ring1 | field_simp

theorem modulus (D : Driver) (β R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall (0:V) R,
    ∀ y ∈ Metric.closedBall (0:V) R, ‖field D β x-field D β y‖ ≤ L*‖x-y‖ := by
  have hc : ContDiff ℝ 1 (field D β) := by
    apply contDiff_pi.mpr
    intro i
    simp only [field,Matrix.mulVec,dotProduct,Fin.sum_univ_two];fun_prop
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:V) R).exists_bound_of_continuousOn
    (hc.continuous_fderiv le_rfl).continuousOn
  have hl := (convex_closedBall (0:V) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (𝕜:=ℝ) (fun _ _ => hc.differentiable le_rfl _)
      (fun x hx => show (‖fderiv ℝ (field D β) x‖₊:ℝ) ≤ (L.toNNReal:ℝ) from
        (hL _ hx).trans (Real.le_coe_toNNReal _))
  refine ⟨L.toNNReal,by positivity,?_⟩
  intro x hx y hy
  simpa only [dist_eq_norm] using hl.dist_le_mul x hx y hy

theorem clocked {s : ℝ} (A B : ℝ → ℝ) (d p q β : ℝ) (X : ℝ → V)
    (hi : ∀ i, IntervalIntegrable (fun u => rate (A u) (B u) d p q β (X u) i) volume 0 s) :
    (∫ u in (0:ℝ)..s, field (make (A u) (B u) d p q) β (X u)) =
    ∑ i, (∫ u in (0:ℝ)..s, rate (A u) (B u) d p q β (X u) i) • move i := by
  simp_rw [←signs]
  rw [intervalIntegral.integral_finset_sum (fun i _ =>
    (hi i).smul_continuousOn (continuousOn_const (c:=move i)))]
  exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_smul_const _ _

end RenewableSelfRevision.FluidAudit
