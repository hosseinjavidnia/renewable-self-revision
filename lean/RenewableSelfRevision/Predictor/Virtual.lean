import RenewableSelfRevision.Predictor.Observation
import RenewableSelfRevision.Predictor.Hidden
import RenewableSelfRevision.Renewal.Series

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Renewal Set Real Finset
open scoped Matrix Classical

variable {S : Type} [Fintype S] {ν : S → ℝ} {K A : Matrix S S ℝ} {p : ℝ}

theorem tail_product (K : Matrix S S ℝ) (n : ℕ) :
    (K^n *ᵥ (1:S → ℝ)) = tailWeight K n := by
  induction n with
  | zero => ext i; simp [tailWeight]
  | succ n ih =>
    rw [pow_succ',←Matrix.mulVec_mulVec,ih]
    rfl

theorem acquisition (ν : S → ℝ) (A K : Matrix S S ℝ) (n : ℕ) :
    alive ν (A*K^n) = mass (ν ᵥ* A) K n := by
  rw [alive_eq,payoff,←Matrix.mulVec_mulVec,tail_product,mass]
  exact Matrix.dotProduct_mulVec ..

def renews (K : Matrix S S ℝ) (G : Set S) (p : ℝ) :=
  ∀ i ∈ G, (∑ j, G.indicator (K i) j) = p

theorem renews_lower {G : Set S} (hk : Subkernel K) (hr : renews K G p)
    (n : ℕ) (i : S) (hi : i ∈ G) : p^n ≤ tailWeight K n i := by
  induction n generalizing i with
  | zero => simp [tailWeight]
  | succ n ih =>
    rw [tailWeight,pow_succ']
    nth_rw 1 [←hr i hi]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ G
    · rw [indicator_of_mem hj]
      exact mul_le_mul_of_nonneg_left (ih j hj) (hk.nn _ _)
    rw [indicator_of_notMem hj,zero_mul]
    exact mul_nonneg (hk.nn _ _) (tail_nonneg hk.nn n j)

theorem acquisition_lower {G : Set S} (hν : Law ν) (ha : Subkernel A) (hk : Subkernel K)
    (hr : renews K G p) (n : ℕ) :
    (∑ i, G.indicator (ν ᵥ* A) i) * p^n ≤ alive ν (A*K^n) := by
  rw [acquisition,mass,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ G
  · rw [indicator_of_mem hi]
    exact mul_le_mul_of_nonneg_left (renews_lower hk hr n i hi) (vec_nn hν ha i)
  rw [indicator_of_notMem hi,zero_mul]
  exact mul_nonneg (vec_nn hν ha i) (tail_nonneg hk.nn n i)

theorem homogeneous (ν : S → ℝ) (A : Matrix S S ℝ) (hr : ∀ i, ∑ j, K i j = p)
    (n : ℕ) : alive ν (A*K^n) = alive ν A * p^n := by
  have hh (n : ℕ) : ∀ i, tailWeight K n i = p^n := by
    induction n with
    | zero => simp [tailWeight]
    | succ n ih =>
      intro i
      simp only [tailWeight,ih,←Finset.sum_mul,hr,pow_succ']
  rw [acquisition]
  simp [mass,hh,alive,Finset.sum_mul]

end RenewableSelfRevision.Predictor


