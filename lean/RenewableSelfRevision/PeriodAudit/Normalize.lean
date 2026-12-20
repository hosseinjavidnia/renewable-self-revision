import RenewableSelfRevision.PeriodAudit.Pair
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

open MeasureTheory
namespace Season
variable (d : Season) (β : ℝ)
def load (x : V) (s : ℝ) := β * (d.linear x s 0 + d.linear x s 1)
def partialLoad (x : V) (s : ℝ) := ∫ t in (0:ℝ)..s, d.load β x t
def accumulated (x : V) (n : ℕ) :=
  ∑ j ∈ Finset.range n, d.partialLoad β (d.turn ^ j *ᵥ x) d.T
def total (x : V) (n : ℕ) (s : ℝ) :=
  1 + d.accumulated β x n + d.partialLoad β (d.turn ^ n *ᵥ x) s
def path (x : V) (n : ℕ) (s : ℝ) : V :=
  fun i => d.linear (d.turn ^ n *ᵥ x) s i / d.total β x n s
theorem load_cont (x : V) : Continuous (d.load β x) :=
  continuous_const.mul ((d.line x 0).add (d.line x 1))
theorem derivative (x : V) (s : ℝ) :
    HasDerivAt (d.partialLoad β x) (d.load β x s) s :=
  intervalIntegral.integral_hasDerivAt_right ((d.load_cont β x).intervalIntegrable _ _)
    ((d.load_cont β x).stronglyMeasurableAtFilter _ _) (d.load_cont β x).continuousAt
theorem partial_cont (x : V) : Continuous (d.partialLoad β x) :=
  continuous_iff_continuousAt.mpr fun s => (d.derivative β x s).continuousAt
theorem cost_linear (a b : ℝ) (x y : V) (s : ℝ) :
    d.partialLoad β (a • x + b • y) s =
    a * d.partialLoad β x s + b * d.partialLoad β y s := by
  have he (t : ℝ) : d.load β (a • x + b • y) t = a * d.load β x t + b * d.load β y t := by
    simp only [load,linear,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold partialLoad
  simp_rw [he]
  rw [intervalIntegral.integral_add ((continuous_const.mul
    (d.load_cont β x)).intervalIntegrable _ _) ((continuous_const.mul
    (d.load_cont β y)).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

variable {β} {x : V} {s : ℝ}
theorem charge (hb : 0 < β) (hx : ∀ i, 0 ≤ x i) (hs : 0 ≤ s) :
    0 ≤ d.partialLoad β x s :=
  intervalIntegral.integral_nonneg hs (fun _ ht =>
    mul_nonneg hb.le (add_nonneg (d.plus hx ht.1 _) (d.plus hx ht.1 _)))
theorem charge_strict (hb : 0 < β) (hx : ∀ i, 0 < x i) :
    0 < d.partialLoad β x d.T := by
  have hp (t : ℝ) (h : 0 ≤ t) : 0 < d.load β x t :=
    mul_pos hb (add_pos (d.above hx h _) (d.above hx h _))
  exact intervalIntegral.integral_pos d.duration (d.load_cont β x).continuousOn
    (fun t ht => (hp t ht.1.le).le) ⟨0,left_mem_Icc.mpr d.duration.le,hp _ le_rfl⟩

theorem on_grid (hx : ∀ i, 0 ≤ x i) (n : ℕ) : ∀ i, 0 ≤ (d.turn^n *ᵥ x) i := by
  induction n with
  | zero => simpa only [pow_zero,one_mulVec] using hx
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec]
    have h := d.plus ih d.duration.le
    simpa only [linear,last] using h

theorem costs (hb : 0 < β) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    0 ≤ d.accumulated β x n :=
  Finset.sum_nonneg fun j _ => d.charge hb (d.on_grid hx j) d.duration.le

theorem paid (hb : 0 < β) (hx : ∀ i, 0 ≤ x i) (n : ℕ) (hs : 0 ≤ s) :
    1 ≤ d.total β x n s :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (d.costs hb hx n))
    (d.charge hb (d.on_grid hx n) hs)

theorem initial (x : V) (β : ℝ) : d.path β x 0 0 = x := by
  ext i
  simp [path,linear,total,accumulated,partialLoad,first]
theorem join (x : V) (β : ℝ) (n : ℕ) : d.path β x n d.T = d.path β x (n+1) 0 := by
  ext i
  simp only [path,linear,last,first,one_mul,mulVec_mulVec,total,accumulated,
    Finset.sum_range_succ,partialLoad,intervalIntegral.integral_same,add_zero,add_assoc,pow_succ']
end Season

end RenewableSelfRevision.PeriodAudit
