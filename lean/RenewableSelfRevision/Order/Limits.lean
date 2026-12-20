import RenewableSelfRevision.Order.Law
import RenewableSelfRevision.Upper.Rates

/-!
# Ordered exponential rates

This step uses the definitions of the rates and monotonicity of the logarithm.
The comparison constants come entirely from the two finite probability bounds.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law Filter Topology Upper Real
open scoped Classical

variable {S A : Type*} [Fintype A] (Q : Law S A) {F : ℝ → ℝ → S → List A → Prop}

theorem mass_probability (n : ℕ) (i : S) (P : List A → Prop) :
    mass Q.weightPath i P n = Q.probability n i P := by
  simp only [mass,probability,Law.expect,smul_eq_mul,mul_ite,mul_one,mul_zero]

theorem ordered_limits (h : TwoSided Q F) (ht : Tolerance F) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᶠ B in atTop, ∀ i,
      ((-b / B^2 : ℝ) : EReal) ≤ gammaInf Q.weightPath F i B ∧
      gammaInf Q.weightPath F i B ≤ gammaSup Q.weightPath F i B ∧
      gammaSup Q.weightPath F i B ≤ ((-a / B^2 : ℝ) : EReal) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  have hl : OrderedLower Q.weightPath F 0 (-b) := by
    filter_upwards [h] with B hB
    filter_upwards [self_mem_nhdsWithin] with ε he
    filter_upwards [hB ε he] with n hn
    intro i
    rw [zero_add,mass_probability]
    exact (hn i).1
  have hu : Ordered Q.weightPath F 0 (-a) := by
    filter_upwards [h] with B hB
    filter_upwards [self_mem_nhdsWithin] with ε he
    filter_upwards [hB ε he] with n hn
    intro i
    rw [zero_add,mass_probability]
    exact (hn i).2
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [lower_gamma Q.weightPath_nn ht hl,upper_gamma Q.weightPath_nn ht hu] with B hb ha
  intro i
  exact ⟨by simpa using hb i,gamma_le _ _ _ _,by simpa using ha i⟩

end RenewableSelfRevision.Order
