import RenewableSelfRevision.Sparse.Branch

/-! Spectral separation of the analytic branch on both sides of zero.
The matrices themselves can have signed entries. Subtract the row at
one fixed site to remove the distinguished eigenvector. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real Module
open scoped Classical Topology ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S]
  (K : Matrix S S ℝ) (v : S → ℝ) (R : ℝ) (o : S) (m : ℕ)

def centered : Matrix S S ℝ := Matrix.of fun i j =>
  (K ^ m) i j - (v i / v o) * (K ^ m) o j

def separated := ∀ i, ∑ j, |centered K v o m i j| < R ^ m

variable {K v R o m}

theorem centered_action (x : S → ℂ) (i : S) :
    ((centered K v o m).map Complex.ofReal *ᵥ x) i =
      (((K ^ m).map Complex.ofReal) *ᵥ x) i -
      ((v i / v o:ℝ):ℂ) * (((K ^ m).map Complex.ofReal) *ᵥ x) o := by
  simp [mulVec,dotProduct,centered,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

theorem center_zero (hv : ∀ i, 0 < v i) (he : K *ᵥ v = R • v) :
    (centered K v o m).map Complex.ofReal *ᵥ (fun i => (v i:ℂ)) = 0 := by
  have hh (i : S) : (((K ^ m).map Complex.ofReal) *ᵥ (fun i => (v i:ℂ))) i = (R:ℂ)^m * v i := by
    simpa [mulVec,dotProduct] using congrArg Complex.ofReal (congrFun (eigen_power he m) i)
  funext i
  rw [centered_action,hh,hh,Complex.ofReal_div,Pi.zero_apply]
  have hn : (v o:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv _).ne'
  field_simp
  ring

theorem centered_bound (hs : separated K v R o m) {z : ℂ} {y : S → ℂ} (hn : y ≠ 0)
    (hy : (centered K v o m).map Complex.ofReal *ᵥ y = z • y) : ‖z‖ < R ^ m := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun i => ‖y i‖) ⟨j,mem_univ _⟩
  have hp := (norm_pos_iff.mpr hj).trans_le (hm j (mem_univ _))
  apply (mul_lt_mul_iff_left₀ hp).mp
  have he := congrFun hy i
  rw [Pi.smul_apply,smul_eq_mul] at he
  rw [←norm_mul,←he,mulVec,dotProduct]
  apply (norm_sum_le _ _).trans_lt
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (hs i) hp)
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  dsimp only
  rw [Matrix.map_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hm k (mem_univ _)) (abs_nonneg _)

theorem power_complex {x : S → ℂ} {z : ℂ} (hx : K.map Complex.ofReal *ᵥ x = z • x)
    (n : ℕ) : (K ^ n).map Complex.ofReal *ᵥ x = z ^ n • x := by
  induction n with
  | zero =>
    have ho : (1:Matrix S S ℝ).map Complex.ofReal = 1 := by
      ext i j
      rw [Matrix.map_apply,Matrix.one_apply,Matrix.one_apply]
      split <;> simp
    rw [pow_zero,ho,one_mulVec,pow_zero,one_smul]
  | succ n ih =>
    rw [pow_succ',show (K * K ^ n).map Complex.ofReal =
      K.map Complex.ofReal * (K ^ n).map Complex.ofReal from Matrix.map_mul (f:=Complex.ofRealHom),
      ←mulVec_mulVec,ih,mulVec_smul,hx,←MulAction.mul_smul,pow_succ]

theorem peripheral (hs : separated K v R o m) (hr : 0 < R)
    (hv : ∀ i, 0 < v i) (he : K *ᵥ v = R • v)
    {z : ℂ} (hz : z ∈ spectrum ℂ (K.map Complex.ofReal)) (hl : R ≤ ‖z‖) :
    z = (R:ℂ) := by
  rw [←Matrix.spectrum_toLin'] at hz
  obtain ⟨x,hx,hn⟩ := (End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  have hx' := End.mem_eigenspace_iff.mp hx
  rw [Matrix.toLin'_apply] at hx'
  let a := x o / (v o:ℂ)
  let w := fun i => (v i:ℂ)
  have hn' : (v o:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv _).ne'
  have hy : x - a • w = 0 := by
    by_contra h
    apply (pow_le_pow_left₀ hr.le hl m).not_gt
    rw [←norm_pow]
    apply centered_bound hs h
    rw [mulVec_sub,mulVec_smul,show (centered K v o m).map Complex.ofReal *ᵥ w = 0 from
      center_zero hv he,smul_zero,sub_zero]
    funext i
    rw [centered_action,power_complex hx',Complex.ofReal_div]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,a,w]
    field_simp
  have hh : K.map Complex.ofReal *ᵥ w = (R:ℂ) • w := by
    funext i
    simpa [w,mulVec,dotProduct] using congrArg Complex.ofReal (congrFun he i)
  have hz' : K.map Complex.ofReal *ᵥ x = (R:ℂ) • x := by
    rw [sub_eq_zero.mp hy,mulVec_smul,hh,smul_comm]
  exact smul_left_injective ℂ hn (hx'.symm.trans hz')

end RenewableSelfRevision.Sparse
