import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Lazy nearest-neighbour walk on cells. The price is applied to the attempted
step even if a reflecting face prevents the motion. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)

abbrev Step (ι : Type*) := Option (ι × Bool)

def clock := 2 * (1 + ∑ i, v i)

def prob : Step ι → ℝ
  | none => 1 - (∑ i, v i) / clock v
  | some (i,_) => v i / (2 * clock v)

def advance (B : ℝ) (x : ι → ℝ) : Step ι → (ι → ℝ)
  | none => x
  | some (i,true) => x + Pi.single i B⁻¹
  | some (i,false) => if x i < B⁻¹ then x else x - Pi.single i B⁻¹

def tilt (v m : ι → ℝ) (B : ℝ) : Step ι → ℝ
  | none => 1
  | some (i,true) => Real.exp ((m i/v i)*B⁻¹)
  | some (i,false) => Real.exp (-(m i/v i)*B⁻¹)

def mass (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ) : ℕ → (ι → ℝ) → ℝ
  | 0, x => if x ∈ G then 1 else 0
  | n+1, x => if x ∈ G then
      ∑ a, prob v a * tilt v m B a * mass v m G B n (advance B x a)
    else 0


end RenewableSelfRevision.TraceWalk
