import RenewableSelfRevision.Predictor.Commit
noncomputable section
namespace RenewableSelfRevision.Replacement
open Filter Topology
variable {N : ℕ} {r : ℝ} {f : ℕ → ℝ}

/-- The harmonic extension of either boundary payoff on the embedded walk. -/
theorem affine (h : ∀ i : ℕ, i + 2 ≤ N → f (i+1) = (f i+f (i+2))/2)
    (j : ℕ) (hj : j ≤ N) :
    f j = f 0 + j * (f 1 - f 0) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₁ h₂ =>
    have hh := h n hj
    have hu := h₁ (by omega)
    have hv := h₂ (by omega)
    push_cast at *
    linarith

theorem harmonic (hn : 0 < N) (ha : f 0 = 0) (hb : f N = 1)
    (h : ∀ i : ℕ, i + 2 ≤ N → f (i+1) = (f i+f (i+2))/2)
    (j : ℕ) (hj : j ≤ N) : f j = j/(N:ℝ) := by
  have hh := affine h N le_rfl
  rw [ha,hb,zero_add,sub_zero] at hh
  rw [affine h j hj,ha,zero_add,sub_zero,eq_div_iff (by positivity)]
  linear_combination -(j:ℝ) * hh

/-- Multiply successive differences by their distance from the far boundary.
Adding the accumulated value cancels the undifferenced term. -/
def flux (N : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ((N:ℝ)-i)*(f (i+1)-f i)+f i

theorem propagated (h : ∀ i : ℕ, i + 2 ≤ N →
    ((N:ℝ)-(i+1))*(f (i+2)-2*f (i+1)+f i) = -(1/r))
    (j : ℕ) (hj : j+1 ≤ N) : flux N f j = flux N f 0 - (j:ℝ)/r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := h j hj
    have hh := ih (by omega)
    unfold flux at *
    push_cast at *
    rw [add_div]
    linarith

theorem origin (hn : 2 ≤ N) (ha : f 0 = 0) (hb : f N = 0)
    (h : ∀ i : ℕ, i + 2 ≤ N →
    ((N:ℝ)-(i+1))*(f (i+2)-2*f (i+1)+f i) = -(1/r)) :
    f 1 / (1/(N:ℝ)) = ((N:ℝ)-1)/r := by
  have hh := propagated h (N-1) (by omega)
  rw [flux,flux,Nat.sub_add_cancel (by omega : 1 ≤ N),hb,ha,Nat.cast_sub (by omega : 1 ≤ N)] at hh
  push_cast at hh
  rw [one_div, div_inv_eq_mul]
  linarith

end RenewableSelfRevision.Replacement
