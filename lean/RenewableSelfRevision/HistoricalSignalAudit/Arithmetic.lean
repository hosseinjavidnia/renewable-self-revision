import RenewableSelfRevision.HistoricalSignalAudit.Lookup
import RenewableSelfRevision.HistoricalInformation.Onset

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Shared
open Finset Filter Topology

variable {d j k : ℕ}

/-- One binary addition stage per retained low bit, then the final carry. -/
def adder : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,c => c
  | n+1,x,y,c =>
    let z := x%2 + y%2 + c
    z%2 + 2*adder n (x/2) (y/2) (z/2)

theorem correct {n x y c : ℕ} (hx : x < 2^n) (hy : y < 2^n) (hc : c ≤ 1) :
    adder n x y c = x+y+c := by
  induction n generalizing x y c with
  | zero => simp only [pow_zero] at hx hy;rw [adder];omega
  | succ n ih =>
    rw [pow_succ] at hx hy
    simp only [adder]
    rw [ih (by omega) (by omega) (by omega)]
    omega

def triple (n x : ℕ) := adder n x (2*x) 0

def repeat3 (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => triple n (repeat3 n x k)

theorem triple_ok {n x : ℕ} (hx : 2*x < 2^n) : triple n x = 3*x := by
  rw [triple,correct (by omega) hx (by omega)]
  omega

theorem repeated {n x k : ℕ} (hx : x*3^k < 2^n) : repeat3 n x k = x*3^k := by
  induction k with
  | zero => simp [repeat3]
  | succ k ih =>
    rw [pow_succ,←mul_assoc] at hx
    rw [repeat3,ih (by omega),triple_ok (by omega),pow_succ]
    ring

def code (d j k : ℕ) := 2^k * 3^(d-j)
def width (d : ℕ) := 2*d+2

theorem limit (hk : k ≤ j) (hj : j ≤ d) : code d j k ≤ 3^d := by
  have he : 2^k ≤ (3:ℕ)^j := (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) k).trans
    (Nat.pow_le_pow_right (by norm_num) hk)
  exact (Nat.mul_le_mul_right _ he).trans_eq (by rw [←pow_add,Nat.add_sub_of_le hj])

theorem bits (d : ℕ) : 2*3^d < 2^width d := by
  have he : (3:ℕ)^d ≤ 4^d := Nat.pow_le_pow_left (by norm_num) d
  rw [width,pow_add,pow_mul]
  norm_num
  have hu : 0 < (4:ℕ)^d := by positivity
  omega

theorem generates (hk : k ≤ j) (hj : j ≤ d) :
    repeat3 (width d) (2^k) (d-j) = code d j k ∧
    (code d j k : ℚ)/3^d = 2^k/3^j := by
  constructor
  · have hh : code d j k < 2^width d := by have := limit hk hj;have := bits d;omega
    exact repeated hh
  unfold code
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,←pow_add,Nat.sub_add_cancel hj]

theorem compares {x y z : ℕ} (hx : x ≤ 3^d) (hy : y ≤ 3^d) (hz : z ≤ 3^d) :
    (x:ℚ)/3^d < (y/3^d+z/3^d)/2 ↔
    adder (width d) x x 0 < adder (width d) y z 0 := by
  have hi := bits d
  rw [correct (by omega) (by omega) (by omega),correct (by omega) (by omega) (by omega),
    ←add_div,lt_div_iff₀ (by norm_num),div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (by positivity)]
  norm_cast
  omega

theorem operations (hj : j ≤ d) (hd : 0 < d) :
    (d-j+2)*width d ≤ 12*d^2 := by
  calc
    _ ≤ (3*d)*(4*d) := by unfold width;gcongr <;> omega
    _ = _ := by ring

end RenewableSelfRevision.HistoricalSignalAudit.Shared
