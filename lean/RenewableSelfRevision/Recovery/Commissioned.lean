import RenewableSelfRevision.Recovery.Propagation
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)
open Guard
open ProbabilityTheory Outcome
variable (R : d.Cache → Bool → d.Ω → Path n)

/-- The applicant is the installed detent. True denotes a physical
match to that applicant, a latent label. A previous incorrect orientation
is allowed to enter the estimate only through an observed refusal. -/
def refused := {w | ¬accepts (d.train false w)}

theorem rejected : 1-ε ≤ d.μ.real d.refused := by
  have he : univ ⊆ d.refused ∪ d.incident false :=
    fun w _ => or_iff_not_imp_right.mpr fun hn hh =>
      Bool.false_ne_true ((d.clean false hn).2.2.2.1.mp hh)
  have ht := (measureReal_mono (μ:=d.μ) he).trans (measureReal_union_le ..)
  rw [measureReal_univ_eq_one] at ht
  linarith [d.margin false]

theorem exists_login (s : Bool) : ∃ w, ∃ h : w ∈ Initial.clearedRoute i d,
    (d.login s h).1 = s := by
  have hp : 0 < d.μ.real (Initial.clearedRoute i d) := lt_of_lt_of_le
    (by linarith [d.small.2]) (Initial.route i d)
  by_contra ht
  have he : Initial.clearedRoute i d = ∅ :=
    eq_empty_of_forall_notMem (fun w h => ht ⟨w,h,rfl⟩)
  simp [he] at hp

def accept (s : Bool) : Measure d.Cache :=
  let default := d.login s (d.exists_login s).choose_spec.choose
  (d.μ.restrict (Initial.clearedRoute i d)).map (fun w =>
    if h : w ∈ Initial.clearedRoute i d then d.login s h else default)
def blank (s : Bool) : ℕ → Measure d.Cache
  | 0 => 0
  | l+1 => (2⁻¹:ℝ≥0∞) • d.accept s + ((2⁻¹:ℝ≥0∞)*d.μ d.refused) • blank s l

theorem accept_mass (s : Bool) :
    d.accept s univ = d.μ (Initial.clearedRoute i d) := by
  rw [accept]
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem mass (s : Bool) (l : ℕ) :
    d.blank s l univ ≤ 1 ∧
    0.9999*(1-(0.5:ℝ)^l) ≤ (d.blank s l).real univ := by
  induction l with
  | zero => simp [blank]
  | succ l ih =>
    have hg : d.μ (Initial.clearedRoute i d) ≤ 1 := prob_le_one
    have hf : d.μ d.refused ≤ 1 := prob_le_one
    constructor
    · rw [blank,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,accept_mass,
        smul_eq_mul,smul_eq_mul]
      exact le_trans (add_le_add (mul_le_of_le_one_right' hg)
        ((mul_le_of_le_one_right' ih.1).trans (mul_le_of_le_one_right' hf))) (by
          rw [←two_mul,ENNReal.mul_inv_cancel (by norm_num) (by finiteness)])
    rw [measureReal_def,blank,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      accept_mass,smul_eq_mul,smul_eq_mul,ENNReal.toReal_add]
    · simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
        ←measureReal_def,pow_succ]
      have hp := Initial.route i d
      have hh := mul_le_mul_of_nonneg_right d.rejected
        (measureReal_nonneg (μ:=d.blank s l) (s:=Set.univ))
      have ht := mul_le_mul_of_nonneg_left ih.2
        (by linarith [d.small.2] : 0 ≤ 1-ε)
      have hu : 0 ≤ (0.5:ℝ)^l := by positivity
      nlinarith [d.small.1,d.small.2]
    · finiteness
    exact ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' ih.1)
      (lt_of_le_of_lt (mul_le_of_le_one_right' hf) (by finiteness)))

def commissioned (p : ℝ) (s : Bool) (l : ℕ) :=
  ENNReal.ofReal p • d.blank s l

theorem loaded (hp : p ∈ Icc (0.998:ℝ) 1) (s : Bool) {l : ℕ} (hl : (0.51:ℝ)^l < 0.001) :
    0.995 < (d.commissioned p s l).real univ ∧ d.commissioned p s l univ ≤ 1 := by
  have hh := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5)
    (by norm_num : (0.5:ℝ) ≤ 0.51) l).trans hl.le
  rw [measureReal_def,commissioned,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [hp.1])]
  refine ⟨?_,(mul_le_of_le_one_right' (d.mass s l).1).trans (ENNReal.ofReal_le_one.mpr hp.2)⟩
  have hw : 0.9988 ≤ (d.blank s l).real univ := by linarith [(d.mass s l).2]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul hp.1 hw (by norm_num) (by linarith [hp.1]))

end Desk
end Tape
end RenewableSelfRevision.Recovery
