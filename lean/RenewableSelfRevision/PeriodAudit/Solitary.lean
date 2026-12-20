import RenewableSelfRevision.PeriodAudit.Fixed
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

open MeasureTheory
def mark (a b H : ℝ) := exp ((a+b)*H)
def initial (a b H β x : ℝ) (n : ℕ) :=
  1 + weightStep a b H β x (2*H) * ∑ i ∈ Finset.range n, mark a b H ^ i
def norm (a b H β x : ℝ) (n : ℕ) (s : ℝ) :=
  initial a b H β x n + mark a b H ^ n * weightStep a b H β x s
def single (a b H β x : ℝ) (n : ℕ) (s : ℝ) :=
  mark a b H ^ n * (x * oneStep a b H s) / norm a b H β x n s
variable {H β x s : ℝ}
theorem fixedStart (a b β x : ℝ) (hh : 0 < H) : single a b H β x 0 0 = x := by
  simp [single,norm,initial,(scalarEnd a b hh).1,weightStep]
theorem fixedJoin (a b β x : ℝ) (hh : 0 < H) (n : ℕ) :
    single a b H β x n (2*H) = single a b H β x (n+1) 0 := by
  simp only [single,norm,initial,(scalarEnd a b hh).1,(scalarEnd a b hh).2,
    show weightStep a b H β x 0 = 0 by simp [weightStep],Finset.sum_range_succ,mark,pow_succ]
  ring

theorem fixedNorm (a b : ℝ) (hh : 0 < H) (hb : 0 < β) (hx : 0 < x)
    (n : ℕ) (hs : 0 ≤ s) :
    1 ≤ norm a b H β x n s := by
  have hc : 0 ≤ weightStep a b H β x s := by
    rcases hs.eq_or_lt with hu|hu
    · simp [←hu,weightStep]
    exact (stepCost a b H hb hx hu).le
  have he := stepCost a b H hb hx (show 0 < 2*H by positivity)
  have ht : 0 < mark a b H := exp_pos _
  exact (le_add_of_nonneg_right (show 0 ≤ weightStep a b H β x (2*H) *
      ∑ i ∈ Finset.range n, mark a b H^i by positivity)).trans
    (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le _) hc))

theorem fixedFlow (a b : ℝ) (hh : 0 < H) (hb : 0 < β) (hx : 0 < x)
    (n : ℕ) (hs : 0 ≤ s) (ht : s ≠ H) :
    HasDerivAt (single a b H β x n)
      (((if s ≤ H then a else b)-β*single a b H β x n s)*single a b H β x n s) s := by
  have hp := (zero_lt_one.trans_le (fixedNorm a b hh hb hx n hs)).ne'
  have hd : HasDerivAt (norm a b H β x n) (mark a b H^n*(β*x*oneStep a b H s)) s :=
    ((partialStep a b H β x s).const_mul _).const_add _
  convert (((scalarFlow a b H ht).const_mul x).const_mul (mark a b H^n)).div hd hp using 1
  unfold single
  field_simp

theorem scalarRate (a b : ℝ) (hh : 0 < H) (hx : 0 < x)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc 0 (2*H)) :
    Tendsto (fun n : ℕ => log (mark a b H ^ n * (x * oneStep a b H (t n))) /
      (n*(2*H)+t n)) atTop (𝓝 ((a+b)/2)) := by
  have hs : 0 < 2*H := by positivity
  have hc := (continuous_const (y:=x)).mul (continuousStep a b H)
  obtain ⟨l,_,hl⟩ := isCompact_Icc.exists_isMinOn ⟨_,ht 0⟩ hc.continuousOn
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn ⟨_,ht 0⟩ hc.continuousOn
  have he : log (mark a b H)/(2*H)=(a+b)/2 := by rw [mark,log_exp]; field_simp
  rw [←he]
  refine logRate (exp_pos _) (Eventually.of_forall (fun n => ⟨hl (ht n),hr (ht n)⟩))
    (mul_pos hx (positiveStep _ _ _ l)) hs (fun n => ?_)
  rw [abs_of_nonneg (ht n).1]; exact (ht n).2

end RenewableSelfRevision.PeriodAudit
