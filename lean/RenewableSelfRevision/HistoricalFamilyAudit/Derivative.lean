import RenewableSelfRevision.HistoricalFamilyAudit.Survival

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Tape
open MeasureTheory Set RenewableSelfRevision.HistoricalFormation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b s : ℝ} (t : Tape μ a b s)

theorem derivative : HasDerivWithinAt (t.pgf true) (RenewableSelfRevision.Family.mean μ (t.count true))
    (Icc (0:ℝ) 1) 1 := by
  let f := fun x => Family.attempts a b (1-s+s*x)
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : t.pgf true x = f x := t.generating true hx
  rw [(t.mean true).2]
  change HasDerivWithinAt (t.pgf true) (a*s/(1-a*b)) _ _
  refine HasDerivWithinAt.congr (f:=f) ?_ he (he _ (right_mem_Icc.mpr zero_le_one))
  apply HasDerivAt.hasDerivWithinAt
  have hh : a*b < 1 := (mul_lt_of_lt_one_right t.ha.1 t.hb.2).trans t.ha.2
  have hd := HasDerivAt.const_add (1-s) (HasDerivAt.const_mul s (hasDerivAt_id' (1:ℝ)))
  have ht := HasDerivAt.const_add (1-a) (HasDerivAt.const_mul (a*(1-b)) hd)
  have hb := HasDerivAt.const_sub (1:ℝ) (HasDerivAt.const_mul (a*b) hd)
  have hn : 1-a*b*(1-s+s*1) ≠ 0 := by simp [(sub_pos.mpr hh).ne']
  refine (ht.div hb hn).congr_deriv ?_
  simp only [mul_one,sub_add_cancel]
  have hp := (sub_pos.mpr hh).ne'
  field_simp [hp]
  ring

end RenewableSelfRevision.HistoricalFamilyAudit.Tape
