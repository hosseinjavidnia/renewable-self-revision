import RenewableSelfRevision.Supply.PathSlot
import RenewableSelfRevision.Ensemble.Marked

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set Ensemble
open scoped Classical
variable {S : Type*} [DecidableEq S] [Fintype S] {K J : Matrix S S ℝ}
  {b u q z v : ℝ} {ν : S → ℝ} {a : Bool → ℝ}

def fullEnd (x : Bool × S) : ℝ := if x.1 then 1 else 0

theorem slot_end (nn : NN K) (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (n : ℕ) (i : S) :
    q*((slots K b u q ^ n) *ᵥ 1) (true,i) ≤ ((slots K b u q ^ n) *ᵥ fullEnd) (true,i) := by
  have he : slots K b u q *ᵥ (q • (1:Bool × S → ℝ)) ≤ slots K b u q *ᵥ fullEnd := by
    rintro ⟨h,j⟩
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,slots_mul,slots_mul]
    cases h
    · simp [fullEnd]
      linarith
    simp [fullEnd,mulVec,dotProduct]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hu.2)) hb]
  cases n with
  | zero => simpa [fullEnd] using hq.2
  | succ n =>
    rw [pow_succ,←smul_eq_mul,←Pi.smul_apply,←mulVec_smul,←mulVec_mulVec,←mulVec_mulVec]
    exact monotone_vec (pow_nn (slots_nn nn hb hu hq) n) he _

namespace Marks
variable {I A : Type*} [Fintype A] (P : Marked I A)

def observe : ℕ → I → ℕ → (I → ℕ → ℝ) → ℝ
  | 0,i,k,F => F i k
  | n+1,i,k,F => ∑ a, P.p i a * observe n (P.next i a) (k+P.mark i a) F

theorem observe_le (n : ℕ) (i : I) (k : ℕ) {F G : I → ℕ → ℝ} (h : ∀ i k, F i k ≤ G i k) :
    observe P n i k F ≤ observe P n i k G := by
  induction n generalizing i k with
  | zero => exact h i k
  | succ n ih =>
    rw [observe,observe]
    exact sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ih _ _) (P.nn _ _))

theorem observe_sub (n : ℕ) (i : I) (k : ℕ) (F G : I → ℕ → ℝ) :
    observe P n i k (fun i k => F i k-G i k) =
    observe P n i k F - observe P n i k G := by
  induction n generalizing i k <;> simp only [observe, *,mul_sub,sum_sub_distrib]

theorem observe_total {x : I → S} (hp : P.projects x 1 K) (n : ℕ) (i : I) (k : ℕ)
    (F : S → ℝ) :
    observe P n i k (fun i _ => F (x i)) = ((K^n) *ᵥ F) (x i) := by
  induction n generalizing i k with
  | zero => simp [observe]
  | succ n ih =>
    rw [observe,pow_succ',←mulVec_mulVec,←hp]
    simp [ih]

theorem observe_plain (n : ℕ) (i : I) (k : ℕ) (f : ℕ → ℝ) :
    observe P n i k (fun _ k => f k) = P.path n i k f := by
  induction n generalizing i k <;> simp only [observe,Marked.path, *]

def enough (x : I → Bool × S) (n m : ℕ) (i : I) :=
  observe P n i 0 (fun j k => if m < k then fullEnd (x j) else 0)

def rare (n m : ℕ) (i : I) := P.path n i 0 (fun k => if k ≤ m then 1 else 0)

variable {T W : Matrix (Bool × S) (Bool × S) ℝ} {x : I → Bool × S}

theorem enough_le (hp : P.projects x 1 T) (n m : ℕ) (i : I) :
    enough P x n m i ≤ ((T^n) *ᵥ 1) (x i) := by
  rw [←observe_total P hp n i 0]
  exact observe_le P _ _ _ (by intro a k; simp [fullEnd]; split_ifs <;> simp)

theorem enough_ge (hp : P.projects x 1 T) (n m : ℕ) (i : I) :
    ((T^n) *ᵥ fullEnd) (x i) - rare P n m i ≤ enough P x n m i := by
  rw [←observe_total P hp n i 0,rare,←observe_plain,←observe_sub]
  apply observe_le
  intro a k
  by_cases h : k ≤ m
  · simp [h,h.not_gt,fullEnd]; split <;> simp
  simp [h,lt_of_not_ge h]

theorem rare_le (hw : P.projects x z W) (hz : z ∈ Ioc (0:ℝ) 1)
    {n m : ℕ} (i : I) {c : ℝ} (hc : 0 ≤ c) (h : 1 ≤ c*z^m) :
    rare P n m i ≤ c * ((W^n) *ᵥ 1) (x i) := by
  have he := P.pgf hw n i 0 c
  rw [pow_zero,mul_one] at he
  rw [←he]
  apply Marked.mono
  intro k
  split
  next hk => exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.1.le hz.2 hk) hc)
  exact mul_nonneg hc (pow_nonneg hz.1.le _)

end Marks
end RenewableSelfRevision.Supply
