import RenewableSelfRevision.Commit.Loss
import RenewableSelfRevision.Predictor.Race
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

/-- Conditional probabilities of the successive physical operations.
The two catalytic duties have reversed high and low assignments. -/
structure Trial where
  reportHi : ℝ
  reportLo : ℝ
  good : ℝ
  bad : ℝ
  pre : ℝ
  old : ℝ
  turn : ℝ
  wait : ℝ
  current : ℝ
  after : ℝ

inductive Act | hold | replace | combined
  deriving DecidableEq, Fintype
namespace Trial
open Act
variable (p : Trial)

def h (s : Bool) := if s then p.reportHi else p.reportLo
def mark (s m : Bool) := if m then p.h s else 1-p.h s
def service (s : Bool) := if s then p.good else p.bad
def prefixMass (s m : Bool) := p.pre/2 * p.mark s m

def route (s : Bool) : Act → ℝ
  | hold => p.old*p.service (!s)*p.current
  | replace => p.turn*p.service s*p.current
  | combined => p.wait*(p.turn*p.service s)*p.after

def live (m : Bool) (a : Act) :=
  ∑ s, p.prefixMass s m * p.route s (if m then a else hold)
def positive := p.prefixMass true true + p.prefixMass false true
def overall (a : Act) := p.live false a + p.live true a
def afterReport (a : Act) := p.live true a / p.positive
def blind := (p.good+p.bad)/2*p.current

theorem normalized : ∑ s, ∑ m, p.prefixMass s m = p.pre := by
  simp [prefixMass,mark]; ring

theorem funded : p.positive = p.pre*(p.reportHi+p.reportLo)/2 := by
  simp [positive,prefixMass,mark,h]; ring

theorem posterior {a : Act} (hp : 0 < p.positive) :
    p.afterReport a =
      p.prefixMass true true / p.positive * p.route true a +
      (1-p.prefixMass true true / p.positive)*p.route false a := by
  simp only [afterReport,live,if_true,Fintype.sum_bool]
  field_simp
  unfold positive
  ring

theorem offer : p.afterReport combined =
    (p.pre/2*(p.reportHi*(p.wait*(p.turn*p.good)*p.after) +
      p.reportLo*(p.wait*(p.turn*p.bad)*p.after))) / p.positive := by
  simp [afterReport,live,route,prefixMass,mark,h,service];ring

theorem lift {a b : Act} (hp : 0 < p.positive) :
    p.overall a < p.overall b ↔ p.afterReport a < p.afterReport b := by
  unfold overall afterReport
  rw [div_lt_div_iff_of_pos_right hp,show p.live false a = p.live false b by simp [live],
    add_lt_add_iff_left]

def passes :=
  0 < p.positive ∧ 4/5 < p.afterReport combined ∧
  p.afterReport hold < p.afterReport replace ∧
  p.afterReport replace < p.afterReport combined ∧
  4/5 < p.overall combined ∧ p.blind < p.overall replace

theorem comparison (hp : p.passes) :
    p.blind < p.overall replace ∧ p.overall replace < p.overall combined ∧
    p.overall hold < p.overall replace :=
  ⟨hp.2.2.2.2.2,(p.lift hp.1).mpr hp.2.2.2.1,(p.lift hp.1).mpr hp.2.2.1⟩

def ideal (a b : ℝ) : Trial := ⟨1,0,1,0,1,1,1,1,a,b⟩

theorem perfect (a b : ℝ) :
    let q := ideal a b
    q.positive = 1/2 ∧ q.afterReport hold = 0 ∧ q.afterReport replace = a ∧
    q.afterReport combined = b ∧ q.overall replace = a ∧ q.overall combined = (a+b)/2 ∧
    q.blind = a/2 := by
  simp [ideal,positive,overall,afterReport,live,blind,route,prefixMass,mark,h,service]
  constructor <;> ring_nf
  norm_num

theorem strict {a b : ℝ} (ha : 4/5 < a) (hb : a < b) : (ideal a b).passes := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := perfect a b
  rw [passes,h0,h1,h2,h3,h4,h5,h6]
  exact ⟨by norm_num,by linarith,by linarith,hb,by linarith,by linarith⟩

end Trial
end RenewableSelfRevision.Commit
