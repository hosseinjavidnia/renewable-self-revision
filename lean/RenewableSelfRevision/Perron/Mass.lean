import RenewableSelfRevision.Perron.Surplus

/-! A lifted law is used only through preservation of positive history weights. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Filter Finset Real Markov Markov.Law
open scoped Topology Classical
variable {S A I Z : Type*} [Fintype A] (P : Block S A) (Q : Law Z A)

def mass (i : S) (F : List A → Prop) (n : ℕ) :=
  ∑ w ∈ (histories A n).filter F, P.weight i w

variable [Fintype S] [Nonempty S]

theorem mass_nn (i : S) (F : List A → Prop) (n : ℕ) : 0 ≤ P.mass i F n :=
  sum_nonneg fun w _ => P.weight_nn i w

theorem lift_weights (p : Z → S)
    (hq : ∀ z a, P.eigen.law.p (p z) a = Q.p z a)
    (hd : ∀ z a, 0 < Q.p z a → p (Q.dest z a) = P.dest (p z) a)
    (z : Z) (w : List A) : P.eigen.law.weightPath (p z) w = Q.weightPath z w := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [weightPath,weightPath,hq]
    rcases (Q.nn z a).eq_or_lt with h|h
    · simp [← h]
    · change _ * P.eigen.law.weightPath (P.dest (p z) a) w = _
      rw [← hd z a h,ih]

theorem mass_shadow {i : S} {z : Z} (hw : ∀ w, P.eigen.law.weightPath i w = Q.weightPath z w)
    (F : List A → Prop) (n : ℕ) :
    P.distortion⁻¹ * Q.probability n z F ≤ P.mass i F n / P.eigen.root^n ∧
    P.mass i F n / P.eigen.root^n ≤ P.distortion * Q.probability n z F := by
  rw [probability_sum,le_div_iff₀ (pow_pos P.eigen.pos n),div_le_iff₀ (pow_pos P.eigen.pos n),
    mul_right_comm (P.distortion⁻¹),mul_right_comm P.distortion]
  simp_rw [← hw]
  have hF (w) (h : w ∈ (histories A n).filter F) :=
    (mem_histories ..).mp (mem_filter.mp h).1
  exact ⟨P.shadow_lower i n _ hF,P.shadow_upper i n _ hF⟩

theorem unrestricted_identity [Fintype I] [Fintype Z]
    (L : I → Z → A → List ℝ) (h : ∀ j, ¬positiveCircuit Q (net (L j)))
    {i : S} {z : Z} (hw : ∀ w, P.eigen.law.weightPath i w = Q.weightPath z w) :
    ∀ᶠ B in atTop, ∀ n, P.mass i (paid Q L B z 0) n = ∑ w ∈ histories A n, P.weight i w := by
  filter_upwards [bounded_channels Q L h] with B hB
  intro n
  rw [mass,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases ha : Q.admissible z w
  · rw [if_pos (hB z w ha)]
  · have hh := le_antisymm (le_of_not_gt fun h' => ha ((Q.weightPath_pos ..).mp h'))
      (Q.weightPath_nn z w)
    simp [P.eigen.telescoping,hw,hh]

variable [Fintype Z] [Nonempty Z] [Fintype I] (L : I → Z → A → List ℝ) (o : Z)

theorem surplus_mass {α δ : ℝ} (hd : 0 < δ) (hdα : δ < α)
    (hm : meanSurplus Q L o) (hα : leastRoot Q L α)
    {i : S} {z : Z} (hw : ∀ w, P.eigen.law.weightPath i w = Q.weightPath z w) :
    ∀ᶠ B in atTop, ∀ n : ℕ,
      (P.distortion * exp 1)⁻¹ * exp (-exp (-(α-δ)*B)*n) ≤
        P.mass i (paid Q L B z 0) n / P.eigen.root^n ∧
      P.mass i (paid Q L B z 0) n / P.eigen.root^n ≤
        (P.distortion * exp 1) * exp (-exp (-(α+δ)*B)*n) := by
  filter_upwards [uniform_surplus Q L o hd hdα hm hα] with B hB
  intro n
  have hh := P.mass_shadow Q hw (paid Q L B z 0) n
  have hD : 0 ≤ P.distortion := zero_le_one.trans P.distortion_ge
  rw [mul_inv,← exp_neg,mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (hB n z).1 (inv_nonneg.mpr hD)).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_left (hB n z).2 hD)⟩

end RenewableSelfRevision.Perron.Block
