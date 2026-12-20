import RenewableSelfRevision.Learning.Response
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

open Set Topology Filter

noncomputable section

namespace RenewableSelfRevision.Learning

/-- Order of observed coordinates is work, constructor, first damage margin,
second damage margin. The rate d is the constructor-loss hazard. -/
structure Rates where
  W : ℝ
  b1 : ℝ
  b2 : ℝ
  r1 : ℝ
  r2 : ℝ
  h : ℝ
  d : ℝ

def start (p : Rates) : Fin 4 → ℝ :=
  ![(p.W+1)/(p.W+2), 1, 1/2, 1/2]

def repair1 (p : Rates) : Fin 4 → ℝ :=
  ![(p.W-p.b1+1)/(p.W+2), 1, 1, 1/2]

def repair2 (p : Rates) : Fin 4 → ℝ :=
  ![(p.W-p.b2+1)/(p.W+2), 1, 1/2, 1]

def decline (p : Rates) : Fin 4 → ℝ :=
  ![(p.r1*p.b1+p.r2*p.b2)/(p.W+2)+(2*p.h+p.d)*(1+(p.W+1)/(p.W+2)),
    2*(2*p.h+p.d), 3*p.h+3*p.d/2-p.r1/2, 3*p.h+3*p.d/2-p.r2/2]

def sensitivity (p : Rates) (α β : ℝ) : Fin 4 → ℝ :=
  ![-(α*p.b1+β*p.b2)/(p.W+2), 0, α/2, β/2]

variable {S : Type*} [Fintype S] {p : Rates}

abbrev Gen (S : Type*) [Fintype S] := (S → ℝ) →L[ℝ] (S → ℝ)

/-- Only the initial row is prescribed. Subsequent fuel inputs, guard changes,
failure rules and latches are included through Q. R is the perturbation
direction on the entire state space for an intervention affecting the rates
at slopes α and β, leaving the starting law fixed. -/
structure TwoDamage (S : Type*) [Fintype S] (p : Rates) (α β : ℝ) where
  v : Fin 4 → S → ℝ
  x : S
  y : S
  z : S
  dead : S
  vx : ∀ i, v i x = start p i
  vy : ∀ i, v i y = repair1 p i
  vz : ∀ i, v i z = repair2 p i
  vd : ∀ i, v i dead = -1
  Q : Gen S
  R : Gen S
  dynamics : ∀ f, Q f x = p.r1*(f y-f x) + p.r2*(f z-f x) + (2*p.h+p.d)*(f dead-f x)
  direction : ∀ f, R f x = α*(f y-f x) + β*(f z-f x)

variable {α β : ℝ}

def readMargin (D : TwoDamage S p α β) (i : Fin 4) : Gen S →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj D.x).comp (ContinuousLinearMap.apply ℝ (S → ℝ) (D.v i))

theorem initial_eval (D : TwoDamage S p α β) (i : Fin 4) :
    readMargin D i 1 = start p i := D.vx i

theorem initial_generator (D : TwoDamage S p α β) (i : Fin 4) :
    readMargin D i D.Q = -decline p i := by
  change D.Q (D.v i) D.x = _
  rw [D.dynamics, D.vx, D.vy, D.vz, D.vd]
  fin_cases i <;> norm_num [decline, start, repair1, repair2, div_eq_mul_inv] <;> ring

theorem initial_direction (D : TwoDamage S p α β) (i : Fin 4) :
    readMargin D i D.R = sensitivity p α β i := by
  change D.R (D.v i) D.x = _
  rw [D.direction, D.vx, D.vy, D.vz]
  fin_cases i <;> norm_num [sensitivity, start, repair1, repair2, div_eq_mul_inv]
  ring

def baseline (D : TwoDamage S p α β) (i : Fin 4) := response (readMargin D i) D.Q

def physicalRow (D : TwoDamage S p α β) (i : Fin 4) := responseSlope (readMargin D i) D.Q D.R

/-- Leading coefficients for the true semigroup and its true parameter derivative. -/
theorem four_rows (D : TwoDamage S p α β) (i : Fin 4) :
    Tendsto (fun t => (start p i - baseline D i t)/t) (𝓝[>] 0) (𝓝 (decline p i)) ∧
    Tendsto (fun t => physicalRow D i t/t) (𝓝[>] 0) (𝓝 (sensitivity p α β i)) := by
  constructor
  · have hh := (response_leading (readMargin D i) D.Q).neg
    simpa only [initial_eval, initial_generator, neg_neg, ← neg_div, neg_sub, baseline] using hh
  · simpa only [physicalRow, initial_direction] using
      response_slope_leading (readMargin D i) D.Q D.R




def switchRate (p : Rates) (q : ℝ) : Rates := {p with r2 := p.r2 + q}

def blend (w a b : ℝ) := (1-w)*a + w*b

def leadingRows (p : Rates) (α β : ℝ) (B J : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ i, Tendsto (fun t => (start p i - B i t)/t) (𝓝[>] 0) (𝓝 (decline p i)) ∧
       Tendsto (fun t => J i t/t) (𝓝[>] 0) (𝓝 (sensitivity p α β i))

theorem blend_limit {f g : ℝ → ℝ} {a b : ℝ} (w : ℝ)
    (hf : Tendsto (fun t => f t/t) (𝓝[>] 0) (𝓝 a))
    (hg : Tendsto (fun t => g t/t) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t => blend w (f t) (g t)/t) (𝓝[>] 0) (𝓝 (blend w a b)) := by
  simpa only [blend, add_div, mul_div_assoc] using (hf.const_mul (1-w)).add (hg.const_mul w)

theorem blend_decline (p : Rates) (q w : ℝ) (i : Fin 4) :
    blend w (decline (switchRate p q) i) (decline (switchRate p (-q)) i) =
      decline (switchRate p ((1-2*w)*q)) i := by
  fin_cases i <;> norm_num [decline, blend, switchRate, div_eq_mul_inv] <;> ring

theorem blend_sensitivity (p : Rates) (q w α β : ℝ) (i : Fin 4) :
    blend w (sensitivity (switchRate p q) α β i) (sensitivity (switchRate p (-q)) α (-β) i) =
      sensitivity (switchRate p ((1-2*w)*q)) α (-β*(2*w-1)) i := by
  fin_cases i <;> norm_num [sensitivity, blend, switchRate, div_eq_mul_inv] <;> ring

/-- Average two physical responses and their derivatives, fixing the posterior.
No commutation assumption on the mode generators enters this calculation. -/
theorem postmark_rows {q : ℝ} (w : ℝ)
    (D : TwoDamage S (switchRate p q) α β)
    (D' : TwoDamage S (switchRate p (-q)) α (-β)) :
    leadingRows (switchRate p ((1-2*w)*q)) α (-β*(2*w-1))
      (fun i t => blend w (baseline D i t) (baseline D' i t))
      (fun i t => blend w (physicalRow D i t) (physicalRow D' i t)) := by
  intro i
  constructor
  · rw [← blend_decline]
    apply (blend_limit (f := fun t => start p i - baseline D i t)
      (g := fun t => start p i - baseline D' i t) w (four_rows D i).1 (four_rows D' i).1).congr'
    exact Eventually.of_forall fun t => by unfold blend; change _ =
      (start p i - ((1 - w)*baseline D i t + w*baseline D' i t))/t; ring
  · rw [← blend_sensitivity]
    exact blend_limit w (four_rows D i).2 (four_rows D' i).2

theorem blend_derivative (w t : ℝ) {q : ℝ}
    (D : TwoDamage S (switchRate p q) α β)
    (D' : TwoDamage S (switchRate p (-q)) α (-β)) (i : Fin 4) :
    HasDerivAt (fun h : ℝ => blend w (response (readMargin D i) (D.Q + h • D.R) t)
      (response (readMargin D' i) (D'.Q + h • D'.R) t))
      (blend w (physicalRow D i t) (physicalRow D' i t)) 0 := by
  unfold blend physicalRow responseSlope
  rw [(response_slope _ _ _ _).deriv, (response_slope _ _ _ _).deriv]
  exact ((response_slope _ _ _ _).const_mul _).add ((response_slope _ _ _ _).const_mul _)

end RenewableSelfRevision.Learning
