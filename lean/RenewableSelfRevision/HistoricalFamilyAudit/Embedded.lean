import RenewableSelfRevision.HistoricalFamilyAudit.Absorption
import RenewableSelfRevision.HistoricalFamilyAudit.Ranks

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Resolvent
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics HistoricalFormation
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S : Type} [Fintype S] {G : Matrix S S ℝ} {a v : S → ℝ}

/-- The additional states are failure and success. State-specific
uniformization permits exact departure probabilities when a i = -G i i. -/
def embedded (G : Matrix S S ℝ) (v a : S → ℝ) : S ⊕ Bool → S ⊕ Bool → ℝ
  | .inl i, .inl j => (if i=j then 1 else 0)+G i j / a i
  | .inl i, .inr true => v i/a i
  | .inl i, .inr false => (-(∑ j,G i j)-v i)/a i
  | .inr b, x => if Sum.inr b=x then 1 else 0

def payoff (G : Matrix S S ℝ) (v : S → ℝ) : S ⊕ Bool → ℝ
  | .inl i => ((-G)⁻¹ *ᵥ v) i
  | .inr true => 1
  | .inr false => 0

theorem row (hk : Killed G) (ha : ∀ i,0 < a i) (hd : ∀ i,-G i i ≤ a i)
    (hv : ∀ i,0 ≤ v i ∧ v i ≤ -(∑ j,G i j)) :
    (∀ i j,0 ≤ embedded G v a i j) ∧ (∀ i,∑ j,embedded G v a i j = 1) := by
  constructor
  · intro i j
    cases i with
    | inr b => simp only [embedded];split <;> norm_num
    | inl i =>
      cases j with
      | inr b =>
        cases b
        · exact div_nonneg (sub_nonneg.mpr (hv i).2) (ha i).le
        exact div_nonneg (hv i).1 (ha i).le
      | inl j =>
        by_cases he : i=j
        · subst j
          rw [embedded,if_pos rfl]
          linarith [(le_div_iff₀ (ha i)).mpr (show (-1:ℝ)*a i ≤ G i i by linarith [hd i])]
        rw [embedded,if_neg he,zero_add]
        exact div_nonneg (hk.off _ _ he) (ha i).le
  · rintro (i|b)
    · rw [Fintype.sum_sum_type,Fintype.sum_bool]
      simp only [embedded,sum_add_distrib,←sum_div]
      simp
      ring
    simp [embedded]

theorem harmonic (hk : Killed G) (h : ∀ i,route G i)
    (v a : S → ℝ) (i : S ⊕ Bool) :
    mean (embedded G v a) (payoff G v) i = payoff G v i := by
  have hr := regular G (contracts hk h zero_lt_one)
  have he : G *ᵥ ((-G)⁻¹ *ᵥ v) = -v := by
    have := show (-G) *ᵥ ((-G)⁻¹ *ᵥ v) = v by
      rw [mulVec_mulVec,mul_nonsing_inv _ hr,one_mulVec]
    rw [neg_mulVec] at this
    exact neg_eq_iff_eq_neg.mp this
  cases i with
  | inr b => simp [mean,embedded]
  | inl i =>
    have hh := congrFun he i
    change (∑ j,G i j * ((-G)⁻¹ *ᵥ v) j) = -v i at hh
    rw [mean,Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [embedded,payoff,add_mul,ite_mul,zero_mul,one_mul,div_mul_eq_mul_div,
      mul_zero,mul_one,sum_add_distrib,←sum_div,hh]
    simp
    ring

end RenewableSelfRevision.HistoricalFamilyAudit.Resolvent
