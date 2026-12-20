import RenewableSelfRevision.SupplyAudit.Principal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace RenewableSelfRevision.Supply.Orbit
open Finset Matrix Sparse PowerSeries Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ)

def pencil := (1 : Matrix S S ℝ⟦X⟧) - Matrix.of (fun i j => X * C (A i j))
def stream : Matrix S S ℝ⟦X⟧ := Matrix.of (coefficients A)

theorem right : pencil A * stream A = 1 := by
  rw [pencil,sub_mul,one_mul]
  ext i j n
  rw [Matrix.sub_apply,map_sub,Matrix.mul_apply,map_sum]
  cases n with
  | zero =>
    simp [stream,coefficients,Matrix.one_apply,mul_assoc]
  | succ n =>
    simp only [stream,of_apply,coefficients,coeff_mk,mul_assoc,coeff_succ_X_mul,
      coeff_C_mul]
    rw [pow_succ',Matrix.mul_apply,sub_self,Matrix.one_apply]
    split <;> simp

theorem inverse : (pencil A)⁻¹ = stream A := Matrix.inv_eq_right_inv (right A)

theorem sampled (K : Matrix S S ℝ) (ν : S → ℝ) (t : ℕ) :
    let A := unit K (rootprice K ν)
    let d := periodLcm K ν
    age K ν t = ∑ i, C ((ν ᵥ* A^t) i) * ∑ j, (pencil (A^d))⁻¹ i j := by
  intro B d
  rw [inverse]
  ext n
  simp only [age_coeff,map_sum,coeff_C_mul,stream,of_apply,coefficients,coeff_mk]
  change survival K ν _ / _ = (ν ᵥ* B^t) ⬝ᵥ (fun i => ∑ j, ((B^d)^n) i j)
  have he : (fun i => ∑ j, ((B^d)^n) i j) = ((B^d)^n) *ᵥ 1 := by
    ext; simp [mulVec,dotProduct]
  rw [he,←dotProduct_mulVec,mulVec_mulVec,←pow_mul,←pow_add,Nat.add_comm t]
  simp only [B,d,survival,dotProduct,mulVec,unit_power,Pi.one_apply,mul_one,←sum_div,
    ←mul_div_assoc]
end RenewableSelfRevision.Supply.Orbit
