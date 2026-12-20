import RenewableSelfRevision.Supply.One

/-! Potential opening and late capture flags, sampled including failed histories. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset
open scoped Classical

abbrev Flag := Bool × Bool

def coin (u : ℝ) (f : Bool) : ℝ := if f then u else 1-u
def flag (u q : ℝ) (f : Flag) : ℝ := coin u f.1 * coin q f.2

def avg (u q : ℝ) : ℕ → (List Flag → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ a, flag u q a * avg u q n (fun w => f (a::w))

def offer (f : Flag) := f.1.toNat
def take (h : ℕ) (f : Flag) := min h (offer f)
def refill (M h : ℕ) (f : Flag) := min M (h + f.2.toNat)
def after (M h : ℕ) (f : Flag) := refill M (h - take h f) f

def uses (M : ℕ) : ℕ → List Flag → ℕ
  | _, [] => 0
  | h, a::w => take h a + uses M (after M h a) w

def finish (M : ℕ) : ℕ → List Flag → ℕ
  | h, [] => h
  | h, a::w => finish M (after M h a) w

def offers : List Flag → ℕ
  | [] => 0
  | a::w => offer a + offers w

def served (b u q : ℝ) (L : ℕ → ℝ) (M h n : ℕ) :=
  avg u q n fun w => b^(n-uses M h w) * L (uses M h w)

def scalar (b u q v : ℝ) (M h n : ℕ) :=
  served b u q (fun k => v^k) M h n

def ideal (b u v : ℝ) := (1-u)*b+u*v
def demand (b u v : ℝ) := u*v/ideal b u v

variable {b u q v : ℝ} {M h n : ℕ}

theorem offer_le (a : Flag) : offer a ≤ 1 := by cases a with | mk f r => cases f <;> simp [offer]

theorem uses_le (h : ℕ) (w : List Flag) : uses M h w ≤ offers w := by
  induction w generalizing h with
  | nil => exact le_rfl
  | cons a w ih => exact Nat.add_le_add (min_le_right _ _) (ih _)

theorem offers_le (w : List Flag) : offers w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => simp only [offers,List.length_cons]; have := offer_le a; omega

theorem coin_nn (hu : 0 ≤ u) (hu' : u ≤ 1) (a : Bool) : 0 ≤ coin u a := by
  cases a <;> simp [coin,hu,hu']

theorem flag_nn (hu : 0 ≤ u) (hu' : u ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (a : Flag) :
    0 ≤ flag u q a := mul_nonneg (coin_nn hu hu' a.1) (coin_nn hq hq' a.2)

theorem sum_flag (u q : ℝ) : ∑ a, flag u q a = 1 := by
  rw [Fintype.sum_prod_type]
  simp [flag,coin]
  ring

theorem avg_const (u q : ℝ) (n : ℕ) (c : ℝ) : avg u q n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg,ih,←sum_mul,sum_flag,one_mul]

theorem avg_mono (hu : 0 ≤ u) (hu' : u ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {f g : List Flag → ℝ} (h : ∀ w, w.length = n → f w ≤ g w) :
    avg u q n f ≤ avg u q n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (ih fun w hw => h (a::w) (by simp [hw])) (flag_nn hu hu' hq hq' _)

theorem avg_congr (u q : ℝ) {f g : List Flag → ℝ}
    (h : ∀ w, w.length = n → f w = g w) : avg u q n f = avg u q n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact sum_congr rfl fun a _ => congrArg (flag u q a * ·)
      (ih fun w hw => h (a::w) (by simp [hw]))

theorem avg_add (u q : ℝ) (n : ℕ) (f g : List Flag → ℝ) :
    avg u q n (fun w => f w + g w) = avg u q n f + avg u q n g := by
  induction n generalizing f g <;> simp [avg, *,mul_add,sum_add_distrib]

theorem avg_mul (u q : ℝ) (n : ℕ) (c : ℝ) (f : List Flag → ℝ) :
    avg u q n (fun w => c * f w) = c * avg u q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

end RenewableSelfRevision.Supply
