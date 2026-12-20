import RenewableSelfRevision.Counting.Scores

/-! When returning from outside the readiness region is impossible,
one terminal test and all mandatory checkpoints agree. Independent
resampling can separate their probabilities exponentially. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Matrix Sparse
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ) (u : S → ℝ)
  (D : Set S)

theorem never_back (h : ∀ i ∉ D, ∀ j ∈ D, M i j = 0) :
    projection D * (M * projection D) = M * projection D := by
  ext i j
  rw [projection,diagonal_mul,mul_diagonal]
  by_cases hi : i ∈ D
  · simp [hi]
  by_cases hj : j ∈ D
  · simp [hi,hj,h i hi j hj]
  simp [hi,hj]

theorem irreversible (h : ∀ i ∉ D, ∀ j ∈ D, M i j = 0) (n : ℕ) :
    readiness D M u n = u ⬝ᵥ (M^n *ᵥ (projection D *ᵥ 1)) / survival M u n := by
  have he (m : ℕ) : projection D * (M * projection D)^m = M^m * projection D := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,never_back M D h,
        pow_succ,Matrix.mul_assoc]
  rw [readiness,← dotProduct_mulVec,mulVec_mulVec,he,← mulVec_mulVec]

namespace Resample
def fresh (a : ℝ) : Matrix Bool Bool ℝ := of fun _ j => if j then a else 1-a
def initial : Bool → ℝ := fun i => if i then 1 else 0
def success (a : ℝ) : Bool → ℝ := (fun _ => a)

theorem constant (a b : ℝ) : fresh a *ᵥ success b = success b := by
  ext i
  simp [mulVec,dotProduct,fresh,success]
  ring

theorem terminal (a : ℝ) (n : ℕ) :
    initial ⬝ᵥ (fresh a^(n+1) *ᵥ initial) / survival (fresh a) initial (n+1) = a ∧
    survival (fresh a) initial (n+1) = 1 := by
  have hs (m : ℕ) (b : ℝ) : fresh a^m *ᵥ success b = success b := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,← mulVec_mulVec,constant,ih]
  have hv : survival (fresh a) initial (n+1) = 1 := by
    rw [survival,show (1 : Bool → ℝ) = success 1 from rfl,hs]
    simp [initial,dotProduct,success]
  have hf : fresh a *ᵥ initial = success a := by
    ext i
    simp [mulVec,dotProduct,fresh,success,initial]
  rw [hv,div_one,pow_succ,← mulVec_mulVec,hf,hs]
  simp [initial,success,dotProduct]

theorem all_checks (a : ℝ) (n : ℕ) :
    readiness {true} (fresh a) initial (n+1) = a^(n+1) := by
  let P := projection ({true} : Set Bool)
  have he (b : ℝ) : (fresh a * P) *ᵥ success b = success (a*b) := by
    ext i
    simp [mulVec,dotProduct,P,projection,mul_diagonal,fresh,success]
  have hs (m : ℕ) : (fresh a * P)^m *ᵥ 1 = success (a^m) := by
    induction m with
    | zero => simp; rfl
    | succ m ih => rw [pow_succ',← mulVec_mulVec,ih,he,pow_succ']
  rw [readiness,(terminal a n).2,div_one]
  rw [hs]
  simp [vecMul_diagonal,projection,initial,success,dotProduct]

end Resample
end RenewableSelfRevision.Counting
