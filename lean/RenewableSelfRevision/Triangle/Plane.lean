import RenewableSelfRevision.Triangle.Rules
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace RenewableSelfRevision.Triangle
open Real

/-- Average on the four ordinary lattice neighbours with ghost values. -/
def plane (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (f (x+1) y + f x (y+1) + f (x-1) y + f x (y-1)) / 4

def u (b : ℕ) := π / ((b:ℝ) + 3)
def k (b : ℕ) := π / (2*((b:ℝ) + 2))
def factorA (b : ℕ) := (cos (u b) + cos (2 * u b)) / 2
def factorB (b : ℕ) := (1 + cos (2 * k b)) / 2

def waveA (b : ℕ) (x y : ℝ) :=
  sin (u b * (x+1)) * sin (u b * (y+1)) *
  (cos (u b * (x+1)) + cos (u b * (y+1)))
def waveB (b : ℕ) (x y : ℝ) :=
  cos (k b * (x+y+1)) * cos (k b * (x-y))

private theorem sum_sin (t z : ℝ) :
    sin (t * ((z+1)+1)) + sin (t * ((z-1)+1)) =
    2 * cos t * sin (t * (z+1)) := by
  rw [show t * ((z+1)+1) = t*(z+1)+t by ring,
      show t * ((z-1)+1) = t*(z+1)-t by ring, sin_add, sin_sub]
  ring

private def product (a b x y : ℝ) := sin (a*(x+1)) * sin (b*(y+1))

private theorem plane_product (a b x y : ℝ) :
    plane (product a b) x y = ((cos a + cos b) / 2) * product a b x y := by
  unfold plane product
  have ha := congrArg (fun z => z * sin (b*(y+1))) (sum_sin a x)
  have hb := congrArg (fun z => sin (a*(x+1)) * z) (sum_sin b y)
  dsimp only at ha hb
  linear_combination ha / 4 + hb / 4

theorem planeA (b : ℕ) (x y : ℝ) :
    plane (waveA b) x y = factorA b * waveA b x y := by
  have w (z r : ℝ) : waveA b z r =
      (product (2*u b) (u b) z r + product (u b) (2*u b) z r)/2 := by
    unfold product waveA
    rw [mul_assoc 2, mul_assoc 2, sin_two_mul, sin_two_mul]
    ring
  have a := plane_product (2*u b) (u b) x y
  have c := plane_product (u b) (2*u b) x y
  unfold plane at *
  simp only [w, factorA]
  linear_combination a/2 + c/2

theorem planeB (b : ℕ) (x y : ℝ) :
    plane (waveB b) x y = factorB b * waveB b x y := by
  let z := k b * (x+y+1)
  let r := k b * (x-y)
  have w : plane (waveB b) x y =
      (cos (z+k b) * cos (r+k b) + cos (z+k b) * cos (r-k b) +
       cos (z-k b) * cos (r-k b) + cos (z-k b) * cos (r+k b)) / 4 := by
    unfold plane waveB z r
    ring_nf
  rw [w]
  change _ = (1 + cos (2*k b)) / 2 * (cos z * cos r)
  rw [cos_two_mul]
  simp only [cos_add, cos_sub]
  ring

theorem waveA_symm (b : ℕ) (x y : ℝ) : waveA b x y = waveA b y x := by
  unfold waveA
  ring

theorem waveB_symm (b : ℕ) (x y : ℝ) : waveB b x y = waveB b y x := by
  unfold waveB
  rw [add_comm x y, ← neg_sub x y, mul_neg, cos_neg]

theorem waveA_edge (b : ℕ) (x y : ℝ) (h : x+y = (b:ℝ)+1) :
    waveA b x y = 0 := by
  have f : u b * (y+1) = π - u b * (x+1) := by
    unfold u
    have hz : (b:ℝ) + 3 ≠ 0 := by positivity
    field_simp
    linarith
  unfold waveA
  rw [f,cos_pi_sub]
  ring

theorem waveB_edge (b : ℕ) (x y : ℝ) (h : x+y = (b:ℝ)+1) :
    waveB b x y = 0 := by
  unfold waveB
  rw [h, show k b * ((b:ℝ)+1+1) = π / 2 by
    unfold k
    have hz : (b:ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring, cos_pi_div_two, zero_mul]

theorem waveA_wall (b : ℕ) (y : ℝ) : waveA b (-1) y = 0 := by
  simp [waveA]

theorem waveB_wall (b : ℕ) (y : ℝ) : waveB b (-1) y = waveB b 0 y := by
  unfold waveB
  rw [show -1+y+1=y by ring, show -1-y=-(y+1) by ring, mul_neg,
      cos_neg, zero_add, zero_sub, mul_neg, cos_neg, mul_comm]

end RenewableSelfRevision.Triangle
