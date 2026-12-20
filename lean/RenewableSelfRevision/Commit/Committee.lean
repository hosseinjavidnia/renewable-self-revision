import RenewableSelfRevision.Commit.License
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated


structure Design where
  active : ℕ
  z : ℚ
  t : ℚ
  e : ℚ
  h : ℚ
  r : ℚ
  digits : ℕ
  signStep : ℚ
  tolerance : ℚ
  gap : ℚ
  anchorDigits : ℕ
  risk : ℚ
  trialDigits : ℕ

structure Instruments where
  axis : Axis.Cell → Device
  focus : Anchor.Query → Device
  challenge : Act → Device

structure Records (D : Instruments) (n : ℕ) where
  j : Data D.axis n
  v : Data D.focus n
  u : Data D.challenge n

structure Board where
  j : Axis.Cell → ℚ
  v : Anchor.Query → ℚ
  u : Act → ℚ

variable (R : Design) {D : Instruments} {n : ℕ}

def observe (x : Records D n) : Board :=
  ⟨Axis.record D.axis R.digits x.j, Axis.record D.focus R.anchorDigits x.v,
   Axis.record D.challenge R.trialDigits x.u⟩

def ready (x : Board) :=
  Anchor.allowed x.v R.signStep R.tolerance R.gap ∧
  Axis.authorized R.active (1-Trial.estimate x.u R.risk hold) x.j R.h R.r R.e

def select (x : Board) :=
  let s := fun i => (Trial.estimate x.u R.risk i:ℝ)
  let f := Trial.guards x.u R.risk
  let ok := fun i => i = combined → ready R x
  chooseBundle (gate ok s ((x.u hold:ℝ)+R.risk) f) s Trial.menu

def control (x : Board) :=
  Axis.output R.active (1-Trial.estimate x.u R.risk hold) R.z x.j R.h R.r

def eligible (δ : ℝ) (x : Records D n) :=
  covered D.axis δ x.j ∧ covered D.focus δ x.v ∧ covered D.challenge δ x.u

def volume (x : Records D n) := chance D.axis x.j * chance D.focus x.v * chance D.challenge x.u

theorem support (D : Instruments) {δ : ℝ} (ha : δ ∈ Ioc (0:ℝ) 1) (hm : 27*δ < 1)
    (hn : 0 < n) :
    ∃ x : Records D n, eligible δ x ∧ 0 < volume x := by
  have hc : Fintype.card Anchor.Query = 4 := by decide
  have ht : Fintype.card Act = 3 := by decide
  have hh : Fintype.card Axis.Cell = 20 := by
    simp [Axis.Cell,Axis.Side,Fintype.card_option]
  obtain ⟨j,hj,h1⟩ := attained D.axis hn ha (by rw [hh];push_cast;linarith [ha.1])
  obtain ⟨v,hv,h2⟩ := attained D.focus hn ha (by rw [hc];push_cast;linarith [ha.1])
  obtain ⟨u,hu,h3⟩ := attained D.challenge hn ha (by rw [ht];push_cast;linarith [ha.1])
  exact ⟨⟨j,v,u⟩,⟨hj,hv,hu⟩,mul_pos (mul_pos h1 h2) h3⟩

structure Calibrated (R : Design) (W : ℕ) (z : ℚ) (d : ℝ) (p : Trial)
    (D : Instruments) : Prop where
  total : 2000 ≤ W
  active : R.active = W
  detent : R.z = z
  positive : 0 < R.t ∧ 0 < R.e ∧ (R.h:ℝ) ∈ Ioc (0:ℝ) 1 ∧ 0 < R.r
  units : 0 < R.signStep ∧ 0 < R.tolerance ∧ 0 < R.gap ∧ 0 < R.risk
  storage : 0 < R.digits ∧ 0 < R.anchorDigits ∧ 0 < R.trialDigits
  matchJ : ∀ i, (D.axis i).value = Axis.truth (Axis.tank W (by have := total;omega)) d R.t R.h i
  matchV : ∀ i, (D.focus i).value =
    Anchor.intact (Real.exp (-(d*2))) (Anchor.perturb R.signStep i)
  matchU : ∀ i, (D.challenge i).value = p.afterReport i

def exercised (D : Instruments) (δ : ℝ) (n : ℕ) :=
  ∀ x : Records D n, eligible δ x →
    let y := observe R x
    ready R y ∧ select R y = some combined ∧ control R y = (0,R.z)

end Integrated
end RenewableSelfRevision.Commit
