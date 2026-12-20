import RenewableSelfRevision.SupplyAudit.Geometric

noncomputable section
namespace RenewableSelfRevision.Supply.Orbit
open Finset Module Submodule Matrix Sparse PowerSeries Filter Topology
open scoped Classical

def coeffs (f : ℝ⟦X⟧) (n : ℕ) := coeff n f

theorem delay {f : ℝ⟦X⟧} (h : small (coeffs f)) : small (coeffs (X*f)) := by
  let V := span ℝ (Set.range (shift (coeffs f)))
  let W := span ℝ ({coeffs (X*f)} : Set (ℕ → ℝ))
  haveI : FiniteDimensional ℝ V := h
  haveI : FiniteDimensional ℝ W := by unfold W; infer_instance
  apply small.of_le (V:=V ⊔ W)
  rintro (_|n)
  · have hh : shift (coeffs (X*f)) 0 = coeffs (X*f) := by ext; simp [shift]
    rw [hh]
    exact mem_sup_right (subset_span (Set.mem_singleton _))
  have hh : shift (coeffs (X*f)) (n+1) = shift (coeffs f) n := by
    ext i
    rw [shift,shift,coeffs,coeffs,show n+1+i=n+i+1 by omega,coeff_succ_X_mul]
  rw [hh]
  exact mem_sup_left (subset_span (Set.mem_range_self _))

theorem difference {f : ℝ⟦X⟧} (h : small (coeffs f)) : small (coeffs ((1-X)*f)) := by
  have hh : coeffs ((1-X)*f) = fun n => coeffs f n - coeffs (X*f) n := by
    ext n
    rw [sub_mul,one_mul,coeffs,map_sub]
    rfl
  rw [hh]
  exact h.minus (delay h)

variable {S : Type} [Fintype S] [DecidableEq S]
def traceMap (A : Matrix S S ℝ) (d t : ℕ) : (S → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v n := v ⬝ᵥ ((A^(d*n+t)) *ᵥ 1)
  map_add' v w := by ext; simp [add_dotProduct]
  map_smul' c w := by ext; simp [smul_dotProduct]

theorem finite_rank (K : Matrix S S ℝ) (ν : S → ℝ) (t : ℕ) :
    small (coeffs (age K ν t)) := by
  let d := periodLcm K ν
  let A := unit K (rootprice K ν)
  let L := traceMap A d t
  apply small.of_le (V:=LinearMap.range L)
  intro k
  refine ⟨ν ᵥ* A^(d*k),?_⟩
  ext n
  change (ν ᵥ* A^(d*k)) ⬝ᵥ ((A^(d*n+t)) *ᵥ 1) = coeff (k+n) (age K ν t)
  rw [←dotProduct_mulVec,mulVec_mulVec,←pow_add,age_coeff]
  rw [show d*k+(d*n+t)=periodLcm K ν*(k+n)+t by unfold d; ring]
  simp only [A,survival,dotProduct,mulVec,unit_power,Pi.one_apply,mul_one,←sum_div,
    ←mul_div_assoc]

end RenewableSelfRevision.Supply.Orbit
