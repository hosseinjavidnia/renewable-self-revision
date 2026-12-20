import RenewableSelfRevision.Verified.Parent.ParentRace
import RenewableSelfRevision.RepairedMean

/-! A parent is observed until its loss or the first hostile entry.
Pre-sample a fresh independent row of channel clocks at each jump.
Read only enabled clocks. Daughter clocks never enter the parent's stream. -/
noncomputable section
namespace RenewableSelfRevision.Parent
open HistoricalBasal.Repaired HistoricalBasal.Repaired.State
open MeasureTheory Set
open scoped ENNReal Classical

inductive Channel where
  | uptake | mend | damage | death | hostile | faithful | changed
  deriving DecidableEq
open Channel

structure Rates where
  q : ℝ
  u : ℝ
  r : ℝ
  d : ℝ
  δ : ℝ
  ρ : ℝ
  b : ℝ
  hq : 0 < q
  hq' : q < 1
  hu : 0 < u
  hr : 0 < r
  hd : 0 < d
  hδ : 0 < δ
  hρ : 0 < ρ
  hb : 0 < b

def Rates.rates (a : Rates) : Rate Channel
  | uptake => ⟨a.u,a.hu⟩
  | mend => ⟨a.r,a.hr⟩
  | damage => ⟨a.d,a.hd⟩
  | death => ⟨a.δ,a.hδ⟩
  | hostile => ⟨a.ρ,a.hρ⟩
  | faithful => ⟨a.b*a.q,mul_pos a.hb a.hq⟩
  | changed => ⟨a.b*(1-a.q),mul_pos a.hb (sub_pos.mpr a.hq')⟩

def active : State → Finset Channel
  | intact => {uptake,damage,death,hostile}
  | charged => {faithful,changed,damage,death,hostile}
  | damaged => {uptake,death,hostile}
  | damagedCharged => {mend,death,hostile}

theorem active_nonempty (s : State) : (active s).Nonempty :=
  ⟨death,by cases s <;> decide⟩

def destination : State → Channel → Option State
  | intact, uptake => some charged
  | intact, damage => some damaged
  | charged, faithful => some intact
  | charged, changed => some intact
  | charged, damage => some damagedCharged
  | damaged, uptake => some damagedCharged
  | damagedCharged, mend => some intact
  | _, _ => none

def emit (A : Finset Channel) (x : Channel → ℝ) (g : Channel → Bool) : Bool :=
  if ∃ i ∈ A, x ∈ win A i ∧ g i = true then true else false

theorem emit_eq {A : Finset Channel} {x : Channel → ℝ} {i : Channel}
    (hi : i ∈ A) (hx : x ∈ win A i) (g : Channel → Bool) :
    emit A x g = g i := by
  unfold emit
  split_ifs with h
  · obtain ⟨j,hj,hx',hg⟩ := h
    have hu : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (disjoint A hi hj hn) hx hx'
    exact hu.symm ▸ hg.symm
  · cases hg : g i with
    | false => rfl
    | true => exact (h ⟨i,hi,hx,hg⟩).elim

theorem emit_meas {A : Finset Channel} {g : Channel → Tape Channel → Bool}
    (h : ∀ i, Measurable (g i)) :
    Measurable (fun w : Tape Channel => emit A (w 0) (fun i => g i w)) := by
  have hm : MeasurableSet {w : Tape Channel | ∃ i ∈ A, w 0 ∈ win A i ∧ g i w = true} := by
    have he : {w : Tape Channel | ∃ i ∈ A, w 0 ∈ win A i ∧ g i w = true} =
        ⋃ i ∈ A, ((Function.eval 0) ⁻¹' win A i ∩ (g i) ⁻¹' {true}) := by
      ext w; simp; aesop
    rw [he]
    exact MeasurableSet.biUnion A.countable_toSet (fun i _ =>
      ((measurable_pi_apply 0) (win_meas A i)).inter (h i (measurableSet_singleton true)))
  exact Measurable.ite hm measurable_const measurable_const

/-- Bit n is true exactly when the n-th jump is a faithful birth.
Once a fatal channel wins all later bits are false. -/
def bit : ℕ → State → Tape Channel → Bool
  | 0, s, w => emit (active s) (w 0) (fun i => decide (i = faithful))
  | n+1, s, w => emit (active s) (w 0) (fun i =>
      match destination s i with
      | none => false
      | some t => bit n t (rest w))

def stream (s : State) (w : Tape Channel) : Run := fun n => bit n s w

theorem bit_meas (n : ℕ) (s : State) : Measurable (bit n s) := by
  induction n generalizing s with
  | zero =>
    exact emit_meas (g:=fun i _ => decide (i = faithful)) (fun _ => measurable_const)
  | succ n ih =>
    refine emit_meas (g:=fun i w => match destination s i with
      | none => false
      | some t => bit n t (rest w)) ?_
    intro i
    dsimp only
    cases destination s i with
    | none => exact measurable_const
    | some t => exact (ih t).comp rest_meas

theorem stream_meas (s : State) : Measurable (stream s) :=
  measurable_pi_lambda _ (fun n => bit_meas n s)

def branch (s : State) (i : Channel) (w : Tape Channel) : Run :=
  match destination s i with
  | none => ended
  | some t => prependMark (decide (i = faithful)) (stream t w)

theorem stream_eq (s : State) (i : Channel) (hi : i ∈ active s) (w : Tape Channel)
    (hx : w 0 ∈ win (active s) i) : stream s w = branch s i (rest w) := by
  funext n
  cases n with
  | zero =>
    rw [stream,bit,emit_eq hi hx]
    unfold branch
    cases h : destination s i with
    | none =>
      have hn : i ≠ faithful := by
        rintro rfl
        cases s <;> simp [active,destination] at h hi
      exact decide_eq_false hn
    | some t => rfl
  | succ n =>
    rw [stream,bit,emit_eq hi hx]
    unfold branch
    cases destination s i <;> rfl

def parent (a : Rates) (s : State) := (draws a.rates).map (stream s)

instance (a : Rates) (s : State) : IsProbabilityMeasure (parent a s) :=
  Measure.isProbabilityMeasure_map (stream_meas s).aemeasurable

def reward (a : Rates) (s : State) (f : Run → ℝ≥0∞) (i : Channel) : ℝ≥0∞ :=
  match destination s i with
  | none => f ended
  | some t => after (parent a) f (decide (i = faithful)) t

theorem prepend_meas (k : Bool) : Measurable (prependMark k) := by
  apply measurable_pi_lambda
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

theorem branch_integral (a : Rates) (s : State) (i : Channel)
    {f : Run → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (branch s i w) ∂draws a.rates) = reward a s f i := by
  unfold branch reward
  cases destination s i with
  | none => simp
  | some t =>
    exact (lintegral_map (hf.comp (prepend_meas _)) (stream_meas t)).symm

theorem row_equation (a : Rates) (s : State) {f : Run → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂parent a s) =
      ∑ i ∈ active s, ENNReal.ofReal ((a.rates i).1 / total a.rates (active s)) *
        reward a s f i := by
  rw [parent,lintegral_map hf (stream_meas s)]
  refine (decompose a.rates (active_nonempty s) (hf.comp (stream_meas s))
    (fun i w => f (branch s i w)) (fun i hi w hw =>
      congrArg f (stream_eq s i hi w hw))).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (_ * ·) (branch_integral a s i hf)

theorem totals (a : Rates) :
    total a.rates (active intact) = a.u+a.d+(a.δ+a.ρ) ∧
    total a.rates (active charged) = a.b+a.d+(a.δ+a.ρ) ∧
    total a.rates (active damaged) = a.u+(a.δ+a.ρ) ∧
    total a.rates (active damagedCharged) = a.r+(a.δ+a.ρ) := by
  simp [total,active,Rates.rates]
  constructor <;> ring

theorem fatal (a : Rates) {z : ℝ} (hz : 0 < z) (v : ℝ≥0∞) :
    ENNReal.ofReal ((a.δ+a.ρ)/z) * v =
      ENNReal.ofReal (a.δ/z) * v + ENNReal.ofReal (a.ρ/z) * v := by
  rw [add_div,ENNReal.ofReal_add (div_pos a.hδ hz).le (div_pos a.hρ hz).le,add_mul]

theorem race (a : Rates) : Race a.q a.u a.r a.d (a.δ+a.ρ) a.b (parent a) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := totals a
  refine ⟨fun _ => inferInstance,?_,?_,?_,?_⟩
  · intro f hf
    rw [row_equation a intact hf,h₁,fatal a (add_pos (add_pos a.hu a.hd) (add_pos a.hδ a.hρ))]
    simp [active,Rates.rates,reward,destination,add_assoc]
  · intro f hf
    rw [row_equation a charged hf,h₂,fatal a (add_pos (add_pos a.hb a.hd) (add_pos a.hδ a.hρ))]
    simp [active,Rates.rates,reward,destination,add_assoc]
  · intro f hf
    rw [row_equation a damaged hf,h₃,fatal a (add_pos a.hu (add_pos a.hδ a.hρ))]
    simp [active,Rates.rates,reward,destination]
  · intro f hf
    rw [row_equation a damagedCharged hf,h₄,fatal a (add_pos a.hr (add_pos a.hδ a.hρ))]
    simp [active,Rates.rates,reward,destination]

theorem mean (a : Rates) :
    expectation (parent a) =
      ENNReal.ofReal (value a.q a.u a.r a.d (a.δ+a.ρ) a.b) :=
  repaired_mean a.hu a.hr a.hd.le (add_pos a.hδ a.hρ) a.hq a.hq'.le a.hb (race a)

theorem bound (a : Rates) :
    ENNReal.ofReal (HistoricalBasal.Hereditary.mean a.q a.u a.b (a.d+(a.δ+a.ρ))) ≤
      expectation (parent a) :=
  lower a.hu a.hr a.hd.le (add_pos a.hδ a.hρ) a.hq a.hq'.le a.hb (race a)

def Rates.faster (a : Rates) {c : ℝ} (hc : a.b < c) : Rates :=
  {a with b := c, hb := a.hb.trans hc}

theorem order (a : Rates) {c : ℝ} (hc : a.b < c) :
    expectation (parent a) < expectation (parent (a.faster hc)) ∧
      expectation (parent (a.faster hc)) ≠ ⊤ :=
  repaired_strict a.hu a.hr a.hd.le (add_pos a.hδ a.hρ) a.hq a.hq'.le a.hb hc
    (race a) (race (a.faster hc))

end RenewableSelfRevision.Parent
