import RenewableSelfRevision.Recovery.Commission
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Initial
open RenewableSelfRevision.Commit Pace
variable (h : Setup n ε α τ)

namespace Fixture
variable {h} (g : Fixture h) (i : Plant) {l : ℕ} {a : ℝ}

def bankOf {I : Type} [Fintype I] (D : I → Device) (l : ℕ) : Slot :=
  ⟨Data D l,inferInstance,Commit.chance D,Commit.normalized D l⟩
def bank (l : ℕ) : Slot := bankOf (g.tests i) l
def numbers (x : Data (g.tests i) l) (j : Fin 5) := (g.tests i j).average (x j)
def credit (l : ℕ) := {x : Data (g.tests i) l | g.pass (g.numbers i x) ∧
  |g.slope (g.numbers i x)-deriv (f h i) 0| < 2*g.floor}

theorem guaranteed (hl : 0 < l) (ha : a ∈ Ioc (0:ℝ) 1) (hw : radius a l < g.threshold) :
    1-5*a ≤ (g.bank i l).prob.real (g.credit i l) := by
  rw [Slot.freq]
  have hh := Commit.joint (g.tests i) hl ha
  letI : DecidableEq (Fin 5) := fun a b => Classical.propDecidable (a = b)
  rw [Fintype.card_fin,Nat.cast_ofNat] at hh
  refine hh.trans (Finset.sum_le_sum ?_)
  intro x _
  have hn := (Commit.normalized (g.tests i) l).nn x
  split
  · rename_i h
    have hg : x ∈ g.credit i l := by
      apply g.succeeds
      intro j
      have he : (g.tests i j).value = g.jobs i j := Trial.hit _ _
      rw [←he]
      exact (h j).trans hw.le
    rw [if_pos hg]
    exact le_rfl
  split
  · exact hn
  exact le_rfl

end Fixture

variable {h} (g : Fixture h) (i : Plant)
    (d : Desk i n ε α τ) {l : ℕ} {a : ℝ}

def clearedRoute : Set d.Ω := {w |
  accepts (d.train true w) ∧ cleared (d.evidence true w) ∧
    Gauge.positive d.offset (d.slopes true w) ∧ ∀ j, d.receipt true j w}

theorem route : 1-ε ≤ d.μ.real (clearedRoute i d) := by
  have hh : univ ⊆ clearedRoute i d ∪ d.incident true := by
    intro w _
    refine or_iff_not_imp_right.mpr fun hn => ?_
    obtain ⟨_,_,hj,ha,hv,hr⟩ := d.clean true hn
    exact ⟨ha.mpr rfl,hv.mpr rfl,hj.mpr rfl,hr⟩
  have ht := (measureReal_mono (μ:=d.μ) hh).trans (measureReal_union_le ..)
  rw [measureReal_univ_eq_one] at ht
  linarith [d.margin true]

theorem productive (hl : 0 < l) (ha : a ∈ Ioc (0:ℝ) 1)
    (he : a ≤ 0.0001) (hw : radius a l < g.threshold) :
    0.99 < ((g.bank i l).prob.prod d.μ).real ((g.credit i l) ×ˢ clearedRoute i d) := by
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  have hp : 0.999 ≤ (g.bank i l).prob.real (g.credit i l) :=
    le_trans (by linarith) (g.guaranteed i hl ha hw)
  have hh : 0.999 ≤ d.μ.real (clearedRoute i d) := le_trans
    (by linarith [d.small.2]) (route i d)
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul hp hh (by norm_num) measureReal_nonneg)

end Initial
end Tape
end RenewableSelfRevision.Recovery
