import RenewableSelfRevision.Admission.Screen
open MeasureTheory ProbabilityTheory Set Real RenewableSelfRevision.Learning
open scoped ENNReal

noncomputable section

namespace RenewableSelfRevision.Admission

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {ι : Type*} [Fintype ι]

/-- The absent index denotes the only contact without a separate intervention. -/
abbrev Wiring := Option (Fin 3) ≃ Fin 4

def perturbation (W : ℝ) (r : Fin 3) : ℝ := if r = 0 then 1/(2*(W+2)) else -1/4

def response (p : Wiring) (W : ℝ) (r : Fin 3) (z : Fin 4) :=
  if z = p (some r) then perturbation W r else 0

def readPort (p : Wiring) (v : Option (Fin 3) → ℝ) (z : Fin 4) :=
  (v (p.symm z) + 1)/2

theorem signatures (p : Wiring) (W w : ℝ) (v : Option (Fin 3) → ℝ) (r : Fin 3)
    (h : v (some r) = if r = 0 then (w+1)/(W+2) else (2-0)/2)
    (z : Fin 4) :
    readPort p (Function.update v (some r)
      (if r = 0 then (w+1+1)/(W+2) else (2-1)/2)) z -
      readPort p v z = response p W r z := by
  by_cases hz : z = p (some r)
  · subst z
    unfold readPort response perturbation
    rw [p.symm_apply_apply,Function.update_self,h,if_pos rfl]
    split <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  · have hh : p.symm z ≠ some r := fun he => hz (p.symm_apply_eq.mp he)
    simp [readPort,Function.update_of_ne hh,response,hz]

abbrev Cells := Fin 3 × Fin 4

theorem port_radius (η n : ℝ) :
    a (Fintype.card Cells) η n = sqrt (2*log (24*n*(n+1)/η)/n) := by
  norm_num [a, Cells]

theorem exact_recovery (p : Wiring) (W : ℝ) (e : Fin 3 → ℝ)
    (f : Fin 3 → Fin 4 → ℝ)
    (gap : ∀ r, 2 * e r < |perturbation W r|)
    (h : ∀ r z, |f r z - response p W r z| ≤ e r) :
    (∀ r z, z ≠ p (some r) → |f r z| < |f r (p (some r))|) ∧
    (∀ z, (∀ r, z ≠ p (some r)) ↔ z = p none) := by
  constructor
  · intro r z hz
    have hu := h r z
    have hl := h r (p (some r))
    simp [response,hz] at hu
    simp only [response,if_true] at hl
    have hab := abs_abs_sub_abs_le_abs_sub (f r (p (some r))) (perturbation W r)
    linarith [(abs_le.mp (hab.trans hl)).1, gap r]
  · intro z
    obtain ⟨x, rfl⟩ := p.surjective z
    cases x <;> simp

theorem identify (T : Cells → Trials μ F) (p : Wiring) {W η b : ℝ}
    {ω : Ω} (h : Covered T η ω)
    (k : Cells → ℕ) (n : Fin 3 → ℝ) (hn : ∀ r, 0 < n r)
    (hk : ∀ r z, retained (T (r,z)) (k (r,z)) ω = n r)
    (hv : ∀ r z, valid (T (r,z)) (k (r,z)) ω (response p W r z) (fun _ => b))
    (gap : ∀ r, 2 * (a (Fintype.card Cells) η (n r) + b) < |perturbation W r|) :
    let f := fun r z => average (T (r,z)) (k (r,z)) ω
    (∀ r z, z ≠ p (some r) → |f r z| < |f r (p (some r))|) ∧
    (∀ z, (∀ r, z ≠ p (some r)) ↔ z = p none) := by
  apply exact_recovery p W _ _ gap
  intro r z
  have hc : cost (T (r,z)) (k (r,z)) ω (fun _ => b) =
      retained (T (r,z)) (k (r,z)) ω * b := (Finset.sum_mul ..).symm
  have hh := h (r,z) (k (r,z)) (by rw [hk]; exact hn r) _ _ (hv r z)
  rwa [width,hc,hk,mul_div_cancel_left₀ _ (hn r).ne'] at hh

end RenewableSelfRevision.Admission
