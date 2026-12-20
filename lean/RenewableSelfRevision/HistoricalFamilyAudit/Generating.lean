import RenewableSelfRevision.HistoricalFamilyAudit.Counts

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Tape
open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {a b s : ℝ} (t : Tape μ a b s)

def pgf (q : Bool) (x : ℝ) := ∫ w,x^(t.count q w) ∂μ

theorem scalar (q : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun w => x^(t.count q w)) μ := by
  refine (integrable_const (μ:=μ) (1:ℝ)).mono'
    (((measurable_of_countable (fun n : ℕ => x^n)).comp (t.countable q)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_one₀ hx.1 hx.2

theorem first_step (q : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    t.pgf q x = 1-a+a*(1-select s q+select s q*x)*(1-b+b*t.pgf q x) := by
  let g (i : Fin 5) (w : Ω) :=
    (if credit q i then x else 1) * (if restart i then x^t.count q w else 1)
  have hg (i : Fin 5) : Measurable (g i) := by
    refine measurable_const.mul ?_
    by_cases h : restart i
    · simp only [if_pos h]
      exact (measurable_of_countable (fun n : ℕ => x^n)).comp (t.countable q)
    · simp [h]
  have eq := t.split (t.scalar q x hx) g hg (by
    intro i
    filter_upwards [t.slice q i] with w hw
    rw [hw,pow_add]
    unfold g
    split_ifs <;> simp)
  unfold pgf
  nth_rw 1 [eq]
  unfold g
  cases q <;> simp +decide [Fin.sum_univ_succ,credit,weight,select,restart,integral_const_mul] <;> ring

theorem generating (q : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    t.pgf q x = HistoricalFormation.Family.attempts a b
      (1-select s q+select s q*x) := by
  have hn : 0 ≤ select s q := by cases q <;> simp [select,t.hs.1.le]
  have hh : 1-select s q + select s q*x ≤ 1 := by
    linarith [mul_le_of_le_one_right hn hx.2]
  exact HistoricalFormation.Family.attemptLaw t.ha t.hb hh (t.first_step q hx) rfl

theorem attempted {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    t.pgf false x = HistoricalFormation.Family.attempts a b x := by
  simpa [select] using t.generating false hx

theorem accepted {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    t.pgf true x = t.pgf false (1-s+s*x) := by
  have h : 1-s+s*x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨add_nonneg (sub_nonneg.mpr t.hs.2) (mul_nonneg t.hs.1.le hx.1),
      by linarith [mul_le_of_le_one_right t.hs.1.le hx.2]⟩
  rw [t.attempted h]
  exact t.generating true hx

theorem none : 1-a ≤ μ.real {w | t.count true w=0} := by
  have hh : t.cell 0 ≤ᵐ[μ] {w | t.count true w=0} := by
    filter_upwards [(ae_restrict_iff' (t.partition 0)).mp (t.slice true 0)] with w hw
    intro h
    simpa +decide [credit,restart] using hw h
  have hm : μ.real (t.cell 0) ≤ μ.real {w | t.count true w=0} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hh)
  rw [t.mass] at hm
  exact hm

end RenewableSelfRevision.HistoricalFamilyAudit.Tape
