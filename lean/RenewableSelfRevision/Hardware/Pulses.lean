import RenewableSelfRevision.Hardware.Lane
import RenewableSelfRevision.Hardware.Tuning
import RenewableSelfRevision.Hardware.Regions

open Set Real MeasureTheory RenewableSelfRevision.Learning RenewableSelfRevision.Formation RenewableSelfRevision.Predictor
noncomputable section
namespace RenewableSelfRevision.Hardware.Lane

/-- Uniform compact margins. Right endpoints on total competition
include the productive channel. H bounds an integrated holding hazard. -/
structure Limits where
  l : ℝ
  B : ℝ
  t : ℝ
  H : ℝ
  J : ℝ
  r : ℝ
  q : ℝ
  lp : 0 < l
  bp : 0 < B
  tp : 0 < t
  rp : 0 < r
  uq : q < 1

inductive Need
  | start | wait | coin | exact | change | grow | first | strobe
  deriving DecidableEq

namespace Limits
variable (c : Limits)

def lower : Need → ℝ
  | .start => (1-exp (-c.l))*exp (-c.H)
  | .wait => exp (-c.H)
  | .coin => 1/2
  | .exact => exp (-(exp c.J))*(1-c.q)
  | .change => exp (-(exp c.J))*c.r
  | .grow => 3/4
  | .first => c.l*(1-exp (-(c.l*c.t)))/c.B
  | .strobe => exp (-c.H)*(c.l*(1-exp (-(c.l*c.t)))/c.B)

theorem pos (a : Need) : 0 < c.lower a := by
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr c.lp))
  have hh := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos c.lp c.tp)))
  have ht := c.lp
  have hb := c.bp
  have hr := c.rp
  have hu := sub_pos.mpr c.uq
  cases a <;> unfold lower <;> positivity

/-- A local score is computed before imposing any later criterion.
The 'grow' primitive is supplied by the feed-window estimate. -/
inductive Score : Need → ℝ → Prop
  | start {a z : ℝ} (ha : c.l ≤ a) (hz : z ≤ c.H) :
      Score .start ((1-exp (-a))*exp (-z))
  | rest {z} (hz : z ≤ c.H) : Score .wait (exp (-z))
  | coin : Score .coin (1/2)
  | exact {L : ℕ} (hL : 0 < L) (j : Fin (L-1) → ℝ)
      (hj : ∀ i, -c.J ≤ j i) {r} (hr : r ∈ Icc c.r c.q) :
      Score .exact (body L j*(1-r))
  | change {L : ℕ} (hL : 0 < L) (j : Fin (L-1) → ℝ)
      (hj : ∀ i, -c.J ≤ j i) {r} (hr : r ∈ Icc c.r c.q) :
      Score .change (body L j*r)
  | grow {z} (hz : 3/4 ≤ z) : Score .grow z
  | first {k b} (hk : c.l ≤ k) (hb : 0 ≤ b) (hu : k+b ≤ c.B) :
      Score .first (repair k b c.t)
  | strobe {k b ℓ w} (hk : c.l ≤ k) (hb : 0 ≤ b) (hu : k+b ≤ c.B) (hl : 0 ≤ ℓ)
      (hd : ℓ*(c.t+w) ≤ c.H) :
      Score .strobe (held k b ℓ c.t w)

theorem margin {a : Need} {r : ℝ} (h : c.Score a r) : c.lower a ≤ r := by
  cases h with
  | start ha hz =>
    exact mul_le_mul (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg ha)) _)
      (exp_le_exp.mpr (neg_le_neg hz)) (exp_pos _).le
        (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (c.lp.le.trans ha))))
  | rest hz => exact exp_le_exp.mpr (neg_le_neg hz)
  | coin => exact le_rfl
  | exact hL j hj hr =>
    obtain ⟨hl,hu,he,_⟩ := aligned hL j hj hr
    exact (mul_le_mul_of_nonneg_right (hl.trans hu) (sub_nonneg.mpr c.uq.le)).trans he
  | change hL j hj hr =>
    obtain ⟨hl,hu,_,he⟩ := aligned hL j hj hr
    exact (mul_le_mul_of_nonneg_right (hl.trans hu) c.rp.le).trans he
  | grow hz => exact hz
  | first hk hb hu => exact (first_contact c.lp hk hb hu c.tp).2
  | @strobe k b ℓ w hk hb hu hl hd =>
    obtain ⟨hp,he⟩ := first_contact c.lp hk hb hu c.tp
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (strain_bounds (c.lp.trans_le hk) hl c.tp).1 (exp_pos (-(ℓ*w))).le)
    rw [mul_right_comm,←exp_add,←neg_add,←mul_add]
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hd)) he hp.le (exp_pos _).le

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Histories are nested events. Conditional scores may be averaged
over earlier states by partition into finitely many disjoint cells. -/
inductive Chain : Set Ω → List Need → Set Ω → Prop
  | done {E} : Chain E [] E
  | more {E F G a t r} (hs : F ⊆ E) (hr : c.Score a r) (he : r*μ.real E ≤ μ.real F)
      (next : Chain F t G) : Chain E (a::t) G

def chance (t : List Need) := (t.map c.lower).prod

theorem positive (t : List Need) : 0 < c.chance t := by
  induction t with
  | nil => simp [chance]
  | cons a t ih => exact mul_pos (c.pos a) ih

theorem path {E F G : Set Ω} {t : List Need} (h : c.Chain μ E t F) (hf : F ⊆ G)
    [IsProbabilityMeasure μ] : c.chance t * μ.real E ≤ μ.real G := by
  induction h with
  | done => exact (one_mul _).le.trans (measureReal_mono hf)
  | @more E H F a t r hs hr he _ ih =>
    change c.lower a * c.chance t * μ.real E ≤ _
    rw [mul_comm (c.lower a),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (c.margin hr)
      measureReal_nonneg).trans he) (c.positive _).le).trans (ih hf)

end Limits

open Need

def basalPulses := [start,grow,coin,first,wait,grow,Need.exact,first,wait,first,grow,wait]
def changePulses := [grow,change,first,wait,strobe,first,first,grow,wait]
def twice := basalPulses ++ changePulses ++ changePulses

end RenewableSelfRevision.Hardware.Lane
