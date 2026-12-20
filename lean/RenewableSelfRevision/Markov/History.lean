import RenewableSelfRevision.Markov.Corrected
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section
namespace RenewableSelfRevision.Markov
open Finset
open scoped Classical
variable {S A : Type*} [Fintype A]

def histories (A : Type*) [Fintype A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n+1 => (univ ×ˢ histories A n).image (fun t : A × List A => t.1 :: t.2)

@[simp] theorem mem_histories (n : ℕ) (w : List A) :
    w ∈ histories A n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [histories]
  | succ n ih => cases w <;> simp [histories,mem_image,Prod.exists,ih]

namespace Law
variable (Q : Law S A) {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]

def weightPath (i : S) : List A → ℝ
  | [] => 1
  | a::w => Q.p i a * weightPath (Q.dest i a) w

theorem weightPath_nn (i : S) (w : List A) : 0 ≤ Q.weightPath i w := by
  induction w generalizing i with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (Q.nn i a) (ih _)

theorem weightPath_pos (i : S) (w : List A) : 0 < Q.weightPath i w ↔ Q.admissible i w := by
  induction w generalizing i with
  | nil => simp [weightPath,admissible]
  | cons a w ih =>
    rw [weightPath,admissible,← ih]; constructor
    · exact fun h => ⟨pos_of_mul_pos_left h (Q.weightPath_nn _ _),pos_of_mul_pos_right h (Q.nn _ _)⟩
    · exact fun h => mul_pos h.1 h.2

def expect (n : ℕ) (i : S) (f : List A → E) :=
  ∑ w ∈ histories A n, Q.weightPath i w • f w

theorem expect_zero (i : S) (f : List A → E) : Q.expect 0 i f = f [] := by
  simp [expect,histories,weightPath]

theorem expect_succ (n : ℕ) (i : S) (f : List A → E) :
    Q.expect (n+1) i f =
      ∑ a, Q.p i a • Q.expect n (Q.dest i a) (fun w => f (a::w)) := by
  have inj : Function.Injective (fun t : A × List A => t.1 :: t.2) := by
    rintro ⟨a,v⟩ ⟨b,w⟩ h
    simpa using h
  unfold expect
  rw [histories,sum_image inj.injOn,sum_product]
  simp only [smul_sum,weightPath,mul_smul]

theorem expect_const (n : ℕ) (i : S) (x : E) :
    Q.expect n i (fun _ => x) = x := by
  induction n generalizing i with
  | zero => rw [expect_zero]
  | succ n ih => rw [expect_succ]; simp only [ih,← sum_smul,Q.total,one_smul]

theorem totalPath (n : ℕ) (i : S) :
    ∑ w ∈ histories A n, Q.weightPath i w = 1 := by
  simpa only [expect,smul_eq_mul,mul_one] using Q.expect_const n i (1:ℝ)

theorem expect_congr {f g : List A → E} {n : ℕ} {i : S}
    (h : ∀ w : List A, w.length = n → Q.admissible i w → f w = g w) :
    Q.expect n i f = Q.expect n i g := by
  refine sum_congr rfl fun w hw => ?_
  rcases (Q.weightPath_nn i w).eq_or_lt with hz|hp
  · rw [← hz,zero_smul,zero_smul]
  · rw [h w ((mem_histories ..).mp hw) ((Q.weightPath_pos ..).mp hp)]

theorem expect_add (n : ℕ) (i : S) (f g : List A → E) :
    Q.expect n i (fun w => f w + g w) = Q.expect n i f + Q.expect n i g := by
  simp only [expect,smul_add,sum_add_distrib]

theorem expect_linear (n : ℕ) (i : S) (f : List A → E) (L : E →ₗ[ℝ] F) :
    Q.expect n i (fun w => L (f w)) = L (Q.expect n i f) := by
  simp [expect,map_sum]

theorem expect_mono {f g : List A → ℝ} {n : ℕ} {i : S}
    (h : ∀ w : List A, w.length = n → f w ≤ g w) :
    Q.expect n i f ≤ Q.expect n i g := by
  exact sum_le_sum fun w hw =>
    mul_le_mul_of_nonneg_left (h w ((mem_histories ..).mp hw)) (Q.weightPath_nn i w)

theorem expect_split (n m : ℕ) (i : S) (f : List A → E) :
    Q.expect (n+m) i f = Q.expect n i
      (fun v => Q.expect m (Q.last i v) (fun w => f (v++w))) := by
  induction n generalizing i f with
  | zero => simp [expect_zero,last]
  | succ n ih =>
    rw [Nat.succ_add,expect_succ,expect_succ]
    refine sum_congr rfl fun a _ => ?_
    rw [ih]
    simp only [List.cons_append,last]

theorem expect_prefix (n m : ℕ) (i : S) (f : List A → E) :
    Q.expect (n+m) i (fun w => f (w.take n)) = Q.expect n i f := by
  rw [expect_split]
  refine Q.expect_congr fun v hv _ => ?_
  simp only [← hv,List.take_left,Q.expect_const]

theorem expect_end (n : ℕ) (i : S) (f : List A → E) :
    Q.expect (n+1) i f = Q.expect n i (fun v => ∑ a, Q.p (Q.last i v) a • f (v++[a])) := by
  rw [expect_split]
  refine Q.expect_congr fun v _ _ => ?_
  rw [expect_succ]
  simp only [expect_zero]

theorem last_append (i : S) (w v : List A) :
    Q.last i (w++v) = Q.last (Q.last i w) v := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => rw [List.cons_append,last,last,ih]

theorem accumulated_append {V : Type*} [NormedAddCommGroup V] (Y : S → A → V)
    (i : S) (w v : List A) :
    Q.accumulated Y i (w++v) =
      Q.accumulated Y i w + Q.accumulated Y (Q.last i w) v := by
  induction w generalizing i with
  | nil => simp [accumulated,last]
  | cons a w ih => rw [List.cons_append,accumulated,accumulated,ih,last,add_assoc]

end Law
end RenewableSelfRevision.Markov
