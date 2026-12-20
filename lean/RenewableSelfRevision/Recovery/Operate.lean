import RenewableSelfRevision.Recovery.Pace
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Pace

structure Setup (n : ℕ) (ε α τ : ℝ) where
  T : ℝ
  m : ℝ
  k : ℝ
  high : 0.00045 < k
  fast : race k ∈ Ioo (1-ε/8) 1
  ht : 2 < T
  hm : 0 < m
  dose : m*T ∈ Ioo (ε/128) (ε/64)
  he : ε ∈ Ioc (0:ℝ) 0.0000001
  ha : α ∈ Ioc (0:ℝ) (ε/32)
  count : precise τ α ε n
  offset : ℚ
  gauge : Gauge.Good offset
  sharp : radius α n < 0.002*offset
  fresh : radius α n < 0.009
  upper : JointLearning.rad α n < 0.009

namespace Setup
variable (h : Setup n ε α τ)

def tip : Plant → ℝ
  | .catalyst => race 0.00045/race h.k
  | .exchange => 1

theorem fast_lower : 0.999 < race h.k := by linarith [h.fast.1,h.he.2]

theorem ratios (i : Plant) : h.tip i ∈ Icc (0:ℝ) 1 := by
  cases i with
  | catalyst =>
    have hh : 0 < race h.k := by linarith [h.fast_lower]
    exact ⟨div_nonneg (by linarith [Contact.low.1]) hh.le,(div_le_one hh).mpr
      (by linarith [Contact.low.2,h.fast_lower])⟩
  | exchange => exact ⟨zero_le_one,le_rfl⟩

theorem live (i : Plant) :
    panel i h.m ∈ survival i ∧ duty i h.m h.T h.k ∈ survival i :=
  health i h.he h.hm h.ht h.dose h.fast

theorem issue (c : Counts n) {a : ℝ} (ha : 0 < a) (hd : a*c.duration < ε/32) :
    ∀ᶠ r in atTop, 0 < r ∧ ∃ device : ∀ i, Desk i n ε α τ,
    ∀ i,
      (device i).panel = panel i h.m ∧ (device i).final = duty i h.m h.T h.k ∧
      (device i).clocks = schedule c h.T h.m a r ∧
      (device i).pilot = (fun j => chain r c.width (c.tests j)) ∧
      (device i).socket true = race h.k ∧ (device i).socket false = race 0.00045 ∧
      (device i).lossRatio = h.tip i := by
  filter_upwards [speed c h.he.1] with r hr
  have hh (b : Bool) : (if b then race h.k else race 0.00045) ∈ Icc (0:ℝ) 1 := by
    split
    · exact ⟨by linarith [h.fast_lower],h.fast.2.le⟩
    exact ⟨by linarith [Contact.low.1],by linarith [Contact.low.2]⟩
  refine ⟨hr.1,fun i => {
    small := h.he
    share := h.ha
    count := h.count
    offset := h.offset
    gauge := h.gauge
    sharp := h.sharp
    fresh := h.fresh
    upper := h.upper
    panel := panel i h.m
    panel_ok := (h.live i).1
    final := duty i h.m h.T h.k
    final_ok := (h.live i).2
    socket := fun b => if b then race h.k else race 0.00045
    socket_ok := hh
    productive := h.fast.1.le
    lossRatio := h.tip i
    registered := h.ratios i
    clocks := schedule c h.T h.m a r
    clock := alive c h.dose h.he.1 ha hd hr.2.1
    pilot := fun j => chain r c.width (c.tests j)
    pilot_ok := fun j => Ioc_subset_Icc_self (hr.2.2 j)
  },fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem service :
    Plant.catalyst.compulsory * duty .catalyst h.m h.T h.k *
      h.tip .catalyst * auxiliary .catalyst =
      panel .catalyst h.m * race 50 * race 3 * race 0.00045 ∧
    Plant.exchange.compulsory * duty .exchange h.m h.T h.k * auxiliary .exchange =
      duty .exchange h.m h.T h.k * 0.05 := by
  have hh : 0 < race h.k := by linarith [h.fast_lower]
  have hg : 0 < race 5 := by linarith [(race_bounds (j:=5) (by norm_num)).1]
  constructor
  · simp only [Plant.compulsory,duty,tip,auxiliary];field_simp
  simp only [Plant.compulsory,auxiliary,lottery.1,lottery.2];ring

end Setup
end Pace
end Tape
end RenewableSelfRevision.Recovery
