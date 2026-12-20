import RenewableSelfRevision.PeriodAudit.Segment
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

namespace Season
variable (d : Season) {β : ℝ} {x : V} {s : ℝ}

theorem smooth (β t : ℝ) : ContDiff ℝ 1 (d.law β t) := by
  apply contDiff_pi.mpr
  intro i
  simp only [law,mulVec,dotProduct,Fin.sum_univ_two]
  fun_prop

def active (β : ℝ) (y : ℝ → V) :=
  ContinuousOn y (Icc 0 d.T) ∧ ∀ s ∈ Ioo 0 d.T, s ≠ d.H → HasDerivAt y (d.law β s (y s)) s

theorem early {y : ℝ → V} (h : d.active β y) : step (d.law β 0) 0 d.H y := by
  have ht : d.H ≤ d.T := by unfold T; linarith [d.hh]
  refine ⟨h.1.mono (Icc_subset_Icc le_rfl ht),?_⟩
  intro s hs
  have hh := h.2 s ⟨hs.1,hs.2.trans_le ht⟩ hs.2.ne
  unfold law at hh ⊢
  simpa only [if_pos d.hh.le,if_pos hs.2.le] using hh

theorem late {y : ℝ → V} (h : d.active β y) : step (d.law β d.T) d.H d.T y := by
  have ht : d.H < d.T := by unfold T; linarith [d.hh]
  refine ⟨h.1.mono (Icc_subset_Icc d.hh.le le_rfl),?_⟩
  intro s hs
  have hh := h.2 s ⟨d.hh.trans hs.1,hs.2⟩ hs.1.ne'
  unfold law at hh ⊢
  simpa only [if_neg ht.not_ge,if_neg hs.1.not_ge] using hh

theorem only {y z : ℝ → V} (hy : d.active β y) (hz : d.active β z)
    (he : y 0 = z 0) : EqOn y z (Icc 0 d.T) := by
  have h := unique (d.smooth β _) (d.early hy) (d.early hz) he
  intro t ht
  rcases le_total t d.H with ha|ha
  · exact h ⟨ht.1,ha⟩
  exact unique (d.smooth β _) (d.late hy) (d.late hz) (h (right_mem_Icc.mpr d.hh.le))
    ⟨ha,ht.2⟩

theorem physical (hb : 0 < β) (hx : base x) (n : ℕ) :
    d.active β (d.path β x n) := by
  constructor
  · apply continuousOn_pi.mpr
    intro i
    exact (d.line _ i).continuousOn.div
      (continuous_const.add (d.partial_cont β _)).continuousOn
      (fun t ht => (zero_lt_one.trans_le (d.paid hb hx.nonneg n ht.1)).ne')
  exact fun s hs h => hasDerivAt_pi.mpr (d.solve hb hx.nonneg n hs.1.le h)

def sequence (β : ℝ) (x : V) (w : ℕ → ℝ → V) :=
  w 0 0 = x ∧ (∀ n, d.active β (w n)) ∧ ∀ n, w (n+1) 0 = w n d.T

theorem solution (hb : 0 < β) (hx : base x) : d.sequence β x (d.path β x) :=
  ⟨d.initial _ _,d.physical hb hx,fun n => (d.join _ _ n).symm⟩

theorem agree (hb : 0 < β) (hx : base x) {w : ℕ → ℝ → V} (hw : d.sequence β x w)
    (n : ℕ) : EqOn (w n) (d.path β x n) (Icc 0 d.T) := by
  have hp := d.solution hb hx
  induction n with
  | zero => exact d.only (hw.2.1 _) (hp.2.1 _) (hw.1.trans hp.1.symm)
  | succ n ih =>
    apply d.only (hw.2.1 _) (hp.2.1 _)
    rw [hw.2.2 n,hp.2.2 n,ih (right_mem_Icc.mpr d.duration.le)]
end Season

end RenewableSelfRevision.PeriodAudit
