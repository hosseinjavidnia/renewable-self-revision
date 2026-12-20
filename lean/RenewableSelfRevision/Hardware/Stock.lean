import RenewableSelfRevision.Hardware.Cycle

open Set Real MeasureTheory
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

/-- Common work and motion chance g includes the two-layer construction,
even on the held branch. Wet common preparation is w, initial exposure
including arrest is a, bridge lock plus faithfulness per edge is k. -/
structure Rates where
  w : ℝ
  a : ℝ
  k : ℝ
  p₀ : ℝ
  γ : ℝ
  g : ℝ
  s : ℝ
  h : ℝ
  l : ℝ
  p : ℝ
  u : ℝ
  q : ℝ
  hw : 0 < w
  ha : 0 < a
  hk : 0 < k
  hp₀ : p₀ ∈ Ioc (1/2:ℝ) 1
  hγ : 0 < γ
  hg : 0 < g
  hs : 0 < s
  hh : l < h
  hl : 0 < l
  hp : 1/2 < p
  hu : u ∈ Ioo (0:ℝ) 1
  hq : 0 < q

namespace Rates
variable (c : Rates)

def flip := c.g*c.u*c.s*c.p*c.h/2
def base := direct c.g c.h c.l
def commission (d : ℕ) :=
  [c.w,c.a,c.k^d,aligned c.h c.l c.p₀/2,c.γ,(1-c.u)*c.base]

/-- At the separate stop we need only reach a live arrest. The charged
growth chance is a lower bound for reaching it before displacement. -/
def steps (d n : ℕ) : Need → List ℝ
  | .blind => [c.w,(c.h+c.l)/2,c.base]
  | .arrest => [c.w,(c.h+c.l)/2,(1-c.u)*c.base,c.g*c.u]
  | .signal => c.commission d ++ [c.flip]
  | .renew => c.commission d ++ List.replicate (n+2) (c.flip*c.q)

def price (d n : ℕ) (e : Need) := (c.steps d n e).prod

theorem positive (d n : ℕ) (e : Need) : 0 < c.price d n e := by
  have hw := c.hw
  have hh := c.hl.trans c.hh
  have hl := c.hl
  have ha := c.ha
  have hk := c.hk
  have hγ := c.hγ
  have hg := c.hg
  have hs := c.hs
  have hp : 0 < c.p := by linarith [c.hp]
  have hq := c.hq
  have hu := c.hu.1
  have hr := sub_pos.mpr c.hu.2
  have hm := (calibration c.hl c.hh c.hp₀ c.hp).1
  cases e <;> simp only [price,steps,List.prod_append,List.prod_replicate,List.prod_cons,
    List.prod_nil,commission,base,direct,flip] <;> positivity

theorem extra (d n : ℕ) :
    c.price d n .renew =
      c.price d n .signal * (c.q^2*c.flip)*(c.flip*c.q)^n := by
  simp [price,steps,pow_add];ring

theorem correlation {mount r y : Bool} (ha : imprint r y mount = true) (last : Bool) :
    change c.g c.s c.u c.h c.l c.p mount r y last = c.flip ∧
    0 < (c.p-1/2)*(c.h-c.l) ∧
    (∀ e z, times (torque mount e z) (times y r) ≠
      times (torque mount (!e) z) (times y r)) :=
  ⟨change_eq _ _ _ _ _ _ ha last,mul_pos (sub_pos.mpr c.hp) (sub_pos.mpr c.hh),
    fun e z => paired mount e z r y⟩

end Rates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

inductive Charged (μ : Measure Ω) : Set Ω → List ℝ → Set Ω → Prop
  | done {E} : Charged μ E [] E
  | step {E F G a t} (hs : F ⊆ E) (ha : 0 ≤ a) (he : a*μ.real E ≤ μ.real F)
      (next : Charged μ F t G) : Charged μ E (a::t) G

theorem debit {E F G : Set Ω} {t : List ℝ} (h : Charged μ E t F)
    (hf : F ⊆ G) [IsProbabilityMeasure μ] : t.prod * μ.real E ≤ μ.real G := by
  induction h with
  | done => exact (one_mul _).le.trans (measureReal_mono hf)
  | @step E H F a t hs ha he h ih =>
    have hp : 0 ≤ t.prod := by
      clear ih hf hs he ha
      induction h with
      | done => exact zero_le_one
      | step _ hl _ _ hi => exact mul_nonneg hl hi
    rw [List.prod_cons,mul_comm a,mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hp).trans (ih hf)

/-- Consequences of two different mechanical restrictions. The primer
never supplies a second trial. A new locked bridge is a one-time event. -/
theorem faithful {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) {m d n : ℕ}
    (h : 2*n ≤ m*d) : p^(m*d/2) ≤ p^n :=
  pow_le_pow_of_le_one hp.1 hp.2 (by omega)

theorem operations {P a m b L M : ℕ} (actual : Fin P → ℕ)
    (h : ∀ i, actual i ≤ a*(1+m+b+L+M)) :
    ∑ i, actual i ≤ a*P*(1+m+b+L+M) := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans_eq ?_
  simp;ring

end RenewableSelfRevision.Hardware.Bearing
