import RenewableSelfRevision.Remote.Physical

/-! Independent Bernoulli exchanges at the end of each funded period.
We integrate over the entire swap word before testing payment. -/
noncomputable section
namespace RenewableSelfRevision.Remote
open Finset Filter Real
open scoped Classical Topology

def lead (s a : Bool) := if a then !s else s
def path (s : Bool) : Word → Word
  | [] => []
  | a::w => s :: path (lead s a) w

def orientation (s : Bool) : Word → Bool
  | [] => s
  | a::w => orientation (lead s a) w

def avg (p : ℝ) : ℕ → (Word → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => (1-p)*avg p n (fun w => f (false::w)) + p*avg p n (fun w => f (true::w))

def test (p : ℝ) (n : ℕ) (s : Bool) (A : Word → Prop) :=
  avg p n (fun w => if A (path s w) then 1 else 0)

def probability (p : ℝ) (B : ℕ) (s : Bool) (n : ℕ) := test p n s (good B)
def band (p : ℝ) (B : ℕ) (z : ℤ) (s : Bool) (n : ℕ) := test p n s (confined B z)

variable {p : ℝ} {a : Bool} {n B : ℕ} {s : Bool}

theorem avg_const (p : ℝ) (n : ℕ) (c : ℝ) : avg p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg,ih]; ring

theorem avg_congr {f g : Word → ℝ} (h : ∀ w, w.length = n → f w = g w) :
    avg p n f = avg p n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact congrArg₂ (· + ·) (congrArg (fun x => (1-p)*x) (ih (fun w hw =>
      h (false::w) (by simp [hw]))))
      (congrArg (fun x => p*x) (ih (fun w hw => h (true::w) (by simp [hw]))))

theorem avg_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Word → ℝ}
    (h : ∀ w, w.length = n → f w ≤ g w) : avg p n f ≤ avg p n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun w hw => h (false::w)
      (by simp [hw]))) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (fun w hw => h (true::w) (by simp [hw]))) hp)

theorem avg_add (p : ℝ) (n : ℕ) (f g : Word → ℝ) :
    avg p n (fun w => f w + g w) = avg p n f + avg p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [avg,avg,avg,ih,ih]; ring

theorem avg_mul (p : ℝ) (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    avg p n (fun w => c * f w) = c * avg p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [avg,avg,ih,ih]; ring

theorem avg_sum (p : ℝ) (n : ℕ) (D : Finset ℤ) (f : ℤ → Word → ℝ) :
    avg p n (fun w => ∑ z ∈ D, f z w) = ∑ z ∈ D, avg p n (f z) := by
  induction D using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert a D ha ih =>
    simp only [sum_insert ha]
    rw [avg_add,ih]

theorem band_zero (p : ℝ) (B : ℕ) (z : ℤ) (s : Bool) :
    band p B z s 0 = if valid B z then 1 else 0 := rfl

theorem band_next (p : ℝ) (B : ℕ) (z : ℤ) (s : Bool) (n : ℕ) :
    band p B z s (n+1) = if valid B z then
      (1-p)*band p B (z+use s) s n + p*band p B (z+use s) (!s) n else 0 := by
  by_cases h : valid B z <;> simp [band,test,avg,path,confined,lead,h,avg_const]

theorem band_lower (hp : 0 ≤ p) (hp' : p ≤ 1) (z : ℤ) :
    band p B z s n ≤ probability p B s n := by
  refine avg_mono hp hp' fun w _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' (interval_to_paid h (starting h).1 (by simpa using (starting h).2)))
  · exact zero_le_one
  exact le_rfl

theorem band_upper (hp : 0 ≤ p) (hp' : p ≤ 1) :
    probability p B s n ≤ ∑ z ∈ Icc (0:ℤ) B, band p B z s n := by
  unfold probability band test
  rw [←avg_sum p n _ (fun z w => if confined B z (path s w) then 1 else 0)]
  refine avg_mono hp hp' fun w _ => ?_
  have hn (z : ℤ) (_ : z ∈ Icc (0:ℤ) B) :
      0 ≤ (if confined B z (path s w) then 1 else 0 : ℝ) := by split <;> simp
  by_cases h : good B (path s w)
  · obtain ⟨z,hz,hh⟩ := (interval_iff _ _).mp h
    simpa only [if_pos hh,if_pos h] using single_le_sum hn hz
  rw [if_neg h]
  exact sum_nonneg hn

end RenewableSelfRevision.Remote
