import RenewableSelfRevision.Recovery.Theorem
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

/-- Exclude even a silent defect of a commissioning instrument.
The same clocks are required on the fair mismatch and scratch reset. -/
def steady (b : Bool) := (d.incident b)ᶜ

theorem steady_loss (b : Bool) :
    1-ε ≤ d.μ.real (d.steady b) ∧ d.μ.real (d.steady b) ≤ 1 := by
  refine ⟨?_,measureReal_le_one⟩
  rw [steady,measureReal_compl (d.legal_event _),measureReal_univ_eq_one]
  linarith [d.margin b]

theorem records {w : d.Ω} (h : w ∈ d.steady true) :
    w ∈ Initial.clearedRoute i d := by
  obtain ⟨_,_,hj,ha,hv,hr⟩ := d.clean true h
  exact ⟨ha.mpr rfl,hv.mpr rfl,hj.mpr rfl,hr⟩

theorem rejects {w : d.Ω} (h : w ∈ d.steady false) :
    w ∈ d.refused := fun hc => Bool.false_ne_true ((d.clean false h).2.2.2.1.mp hc)

def stored (s : Bool) : Measure d.Cache :=
  let default := d.login s (d.exists_login s).choose_spec.choose
  (d.μ.restrict (d.steady true)).map (fun w =>
    if h : w ∈ Initial.clearedRoute i d then d.login s h else default)

theorem stored_mass (s : Bool) :
    d.stored s univ = d.μ (d.steady true) := by
  rw [stored]
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem origin (s : Bool) (x : d.Cache) (hx : 0 < d.stored s {x}) :
    ∃ (w : d.Ω) (h : w ∈ d.steady true), x = d.login s (d.records h) := by
  rw [stored] at hx
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x),
    Measure.restrict_apply (d.legal_event _)] at hx
  obtain ⟨w,hw,h⟩ := nonempty_of_measure_ne_zero hx.ne'
  exact ⟨w,h,hw.symm.trans (dif_pos (d.records h))⟩

/-- The fair applicant's orientation is sampled afresh. With a
clean refusal a new separately funded test is permitted. With a
clean acceptance the paid rank record is carried, unchanged. -/
def slate (s : Bool) : ℕ → Measure d.Cache
  | 0 => 0
  | l+1 => (2⁻¹:ℝ≥0∞) • d.stored s + ((2⁻¹:ℝ≥0∞)*d.μ (d.steady false)) • slate s l

theorem slate_bounds (s : Bool) (l : ℕ) :
    d.slate s l univ ≤ 1 ∧ 0.9999*(1-(0.5:ℝ)^l) ≤ (d.slate s l).real univ := by
  induction l with
  | zero => simp [slate]
  | succ l ih =>
    have hg : d.μ (d.steady true) ≤ 1 := prob_le_one
    have hf : d.μ (d.steady false) ≤ 1 := prob_le_one
    constructor
    · rw [slate,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,stored_mass,
        smul_eq_mul,smul_eq_mul]
      exact le_trans (add_le_add (mul_le_of_le_one_right' hg)
        ((mul_le_of_le_one_right' ih.1).trans (mul_le_of_le_one_right' hf))) (by
          rw [←two_mul,ENNReal.mul_inv_cancel (by norm_num) (by finiteness)])
    rw [measureReal_def,slate,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      stored_mass,smul_eq_mul,smul_eq_mul,ENNReal.toReal_add]
    · simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
        ←measureReal_def,pow_succ]
      have hp := (d.steady_loss true).1
      have hh := mul_le_mul_of_nonneg_right (d.steady_loss false).1
        (measureReal_nonneg (μ:=d.slate s l) (s:=Set.univ))
      have ht := mul_le_mul_of_nonneg_left ih.2
        (by linarith [d.small.2] : 0 ≤ 1-ε)
      have hu : 0 ≤ (0.5:ℝ)^l := by positivity
      nlinarith [d.small.1,d.small.2]
    · finiteness
    exact ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' ih.1)
      (lt_of_le_of_lt (mul_le_of_le_one_right' hf) (by finiteness)))


end RenewableSelfRevision.Recovery.Tape.Desk

