import RenewableSelfRevision.Kinetic.Compiler

/-! A positive measured event of the paid retry protocol. Construction,
load, quench and readout each have a unit-rate clock with a unit cutoff.
The independent failure clock runs across the entire attempt. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Precision
open Set Real Filter Topology MeasureTheory ProbabilityTheory First Chamber
open scoped Classical

variable {l H ε δ L η J r p a b : ℝ} {m n k : ℕ}

abbrev Waits (n : ℕ) := Fin (3*n+1) → ℝ
abbrev Trial (n : ℕ) := (Tapes n × Waits n) × ℝ

def auxiliary (n : ℕ) := Measure.pi fun _ : Fin (3*n+1) => Boundary.Clock.timer 1
def short (n : ℕ) : Set (Waits n) := Set.univ.pi fun _ => Ioc (0:ℝ) 1
def law (n : ℕ) (a b : ℝ) :=
  ((draws n a b).prod (auxiliary n)).prod (Boundary.Clock.timer 1)

instance (n : ℕ) : IsProbabilityMeasure (auxiliary n) := by unfold auxiliary; infer_instance
instance (n : ℕ) (a b : ℝ) : IsProbabilityMeasure (draws n a b) := by unfold draws; infer_instance

instance (n : ℕ) (a b : ℝ) : IsProbabilityMeasure (law n a b) := by
  unfold law auxiliary draws
  infer_instance

theorem positive_short (n : ℕ) : 0 < (auxiliary n).real (short n) :=
  product_pos (fun _ => tick_mass zero_lt_one le_rfl zero_lt_one)

namespace Timer

variable (T : Timer l H ε δ L η J)

def memory := tick T.res (stopTime l) + 4
def deadline : ℝ := 2+T.count*(T.memory+stopTime l+3)
def branch (k : ℕ) (a b : ℝ) : Set (Trial T.count) :=
  (wanted T.count T.res k a b ×ˢ short T.count) ×ˢ Boundary.Clock.quiet 1 T.deadline

theorem stop_pos (hl : 0 < l) : 0 < stopTime l := by unfold stopTime; positivity

theorem ample : 0 < T.deadline := by
  have hu := stop_pos T.low
  unfold deadline
  positivity

theorem measurable (k : ℕ) (a b : ℝ) : MeasurableSet (T.branch k a b) :=
  ((measurable_wanted _ _ _ _ _).prod (MeasurableSet.pi (to_countable _)
    (fun _ _ => measurableSet_Ioc))).prod (Boundary.Clock.quiet_measurable _ _)

theorem probability (ha : 0 < a) (hb : 0 < b) (hr : a+b ∈ Icc l H) (k : ℕ) :
    0 < (law T.count a b).real (T.branch k a b) := by
  rw [law,branch,Boundary.Clock.padded _ zero_le_one T.ample.le,measureReal_prod_prod]
  exact mul_pos (mul_pos (T.possible ha hb hr k) (positive_short _)) (exp_pos _)

theorem finishes {v : Waits T.count} (hv : v ∈ short T.count) :
    (∑ i, v i) + T.count*(T.memory+stopTime l) < T.deadline := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hv i (Set.mem_univ _)).2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  push_cast at he
  unfold deadline
  linarith

def correct (a b : ℝ) (z : Trial T.count) :=
  let w := z.1.1
  let c := z.1.2
  let j := Bench.finish (Bench.ledger w) 0 true
  let y := (j:ℝ)/T.count
  let e := rad η J T.count
  let D := T.spreadSet l (T.same (fun i => time (w i)))
  (∀ i, c i ∈ Ioc 0 1) ∧ (∀ i, time (w i) ∈ Ioc 0 (stopTime l)) ∧
  (∑ i, c i) + T.count*(T.memory+stopTime l) < T.deadline ∧ T.deadline < z.2 ∧
  Steps (Bench.cap T.count T.memory) (Bench.charges T.memory)
    (Bench.initial T.count T.memory)
    (Bench.build T.count T.memory :: Bench.word T.memory (Bench.ledger w) 0 0)
    (Bench.ready 0 (T.count*T.memory) (Bench.finish (Bench.ledger w) 0)) ∧
  Bench.available T.count T.memory (Bench.ledger w) 0 0 ∧
  a+b ∈ D ∧ sSup D - sInf D < ε ∧
  mark a b ∈ Icc (lo y e) (hi y e) ∧ hi y e - lo y e < δ

theorem witness (ha : 0 < a) (hb : 0 < b) (hr : a+b ∈ Icc l H) :
    ∃ B : Set (Trial T.count), MeasurableSet B ∧ 0 < (law T.count a b).real B ∧
      ∀ z ∈ B, T.correct a b z := by
  have hm := mark_range ha.le hb
  obtain ⟨k,hk,hm'⟩ := T.marks ⟨hm.1,hm.2.le⟩
  refine ⟨T.branch k a b,T.measurable _ _ _,T.probability ha hb hr _,?_⟩
  rintro ⟨⟨w,c⟩,x⟩ ⟨⟨hw,hc⟩,hx⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := T.observe ha hb hr hk hw
  obtain ⟨h₅,h₆⟩ := Bench.installed w T.memory
  unfold correct
  dsimp only
  refine ⟨fun i => hc i (Set.mem_univ _),h₂,T.finishes hc,hx zero_lt_one,h₅,h₆,h₃,h₄,?_⟩
  rw [Bench.reads,h₁]
  exact hm'

theorem valid (w : List Bench.Outcome) (hw : w.length = T.count) :
    Charged (Bench.charges T.memory) ∧
    Steps (Bench.cap T.count T.memory) (Bench.charges T.memory)
      (Bench.initial T.count T.memory)
      (Bench.build T.count T.memory :: Bench.word T.memory w 0 0)
      (Bench.ready 0 (T.count*T.memory) (Bench.finish w 0)) ∧
    Bench.available T.count T.memory w 0 0 := by
  have he := Bench.batch T.memory w
  rw [hw] at he
  exact ⟨Bench.charged (by unfold memory; omega),he⟩

end Timer
end RenewableSelfRevision.Kinetic.Precision
