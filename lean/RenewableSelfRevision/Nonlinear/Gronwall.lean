import RenewableSelfRevision.Nonlinear.Quadrature

/-! Discrete Gronwall comparison. The cumulative perturbation is paid
once over the window even when a step contains many subpayments. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n : ℕ} {Δ ω η A : ℝ}
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {t : ℕ → Time T} {q : ℕ → ℕ}
  {z y : ℕ → κ → ℝ} {v w : Path κ T} {x : κ → ℝ}

def allowance (K : ℝ≥0) (A r : ℝ) := A * exp (2*K*r)

theorem allowance_mono (K : ℝ≥0) (ha : 0 ≤ A) : Monotone (allowance K A) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))) ha

theorem allowance_step (K : ℝ≥0) (ha : 0 ≤ A) (s r : ℝ) :
    allowance K A s + 2*((r-s)*(K * allowance K A s)) ≤ allowance K A r := by
  unfold allowance
  calc
    _ = A * exp (2*K*s) * (2*K*(r-s)+1) := by ring
    _ ≤ A * exp (2*K*s) * exp (2*K*(r-s)) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
    _ = _ := by rw [mul_assoc,← exp_add]; ring_nf

namespace Euler
variable (h : Euler n b t q z y) {j : ℕ}
include h

theorem state_bound (hm : Mesh n t q Δ) (hd : 0 ≤ Δ) (hω : 0 ≤ ω)
    (hj : j ≤ n) (hv : Solves b x w v) (hp : Osc (center w+integ b v) Δ ω)
    (hz : ∀ i ≤ n, dist (z i) (center w (t i)) ≤ η)
    (hx : dist (y 0) x + 2*η + 2*ω ≤ A) {E : ℝ}
    (hu : ∀ i ≤ j, A+2*dist (driftSum b t q y i) (integ b v (t i)) ≤ E) :
    dist (y j) (v (t j)) + ω ≤ E := by
  have he (i : ℕ) (hi : i ≤ j) :
      dist (drive b t q z y i) ((center w+integ b v) (t i)) ≤ η+(E-A)/2 := by
    rw [drive,ContinuousMap.add_apply]
    exact (dist_add_add_le ..).trans (add_le_add (hz i (hi.trans hj)) (by linarith [hu i hi]))
  have hl := h.compare hm hd hj hp hω he x
  rw [show reflect x (center w+integ b v) = v from hv] at hl
  linarith

theorem drift_bound (hb : LipschitzWith K b)
    (hm : Mesh n t q Δ) (hd : 0 ≤ Δ) (hω : 0 ≤ ω) (hj : j ≤ n)
    (hv : Solves b x w v) (hp : Osc (center w+integ b v) Δ ω) (hf : Osc v Δ ω)
    (hz : ∀ i ≤ n, dist (z i) (center w (t i)) ≤ η)
    (ha : 0 ≤ A) (hx : dist (y 0) x + 2*η + 2*ω ≤ A) :
    ∀ i ≤ j, A+2*dist (driftSum b t q y i) (integ b v (t i)) ≤
      allowance K A (t j).val := by
  induction j with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp [driftSum,integ_apply _ _ hb.continuous,h.start,allowance]
  | succ j ih =>
    have hj' : j < n := hj
    have hu := ih hj'.le
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · have hq := h.past j hj'
      have hs := h.state_bound hm hd hω (hq.trans hj'.le) hv hp hz hx
        (fun i hi => hu i (hi.trans hq))
      have he := h.quadrature hb hm hj' hf hs
      have hl := allowance_step K ha (t j).val (t (j+1)).val
      unfold stepSize at he
      linarith only [hu j le_rfl,he,hl]
    · exact (hu i (Nat.le_of_lt_succ hi)).trans
        (allowance_mono K ha (show (t j).val ≤ (t (j+1)).val from h.mono j hj'))

theorem estimate (hb : LipschitzWith K b)
    (hm : Mesh n t q Δ) (hd : 0 ≤ Δ) (hω : 0 ≤ ω)
    (hp : Osc (center w+integ b (flow b x w)) Δ ω) (hf : Osc (flow b x w) Δ ω)
    (hz : ∀ i ≤ n, dist (z i) (center w (t i)) ≤ η)
    (hj : j ≤ n) :
    dist (y j) (flow b x w (t j)) + ω ≤
      (dist (y 0) x + 2*η + 2*ω)*exp (2*K*T) := by
  have hη := dist_nonneg.trans (hz 0 (Nat.zero_le _))
  have ha : 0 ≤ dist (y 0) x + 2*η + 2*ω := by positivity
  have hu := h.drift_bound hb hm hd hω hj (solve x w hb) hp hf hz ha le_rfl
  exact (h.state_bound hm hd hω hj (solve x w hb) hp hz le_rfl hu).trans
    (allowance_mono K ha (t j).property.2)

end Euler
end RenewableSelfRevision.Nonlinear
