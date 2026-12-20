import RenewableSelfRevision.Sparse.Growth

/-! A strictly positive test vector need not come from an irreducible
matrix. Its eigenvalue controls the complex spectrum and every nonzero
nonnegative initial law. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real Module
open scoped Classical Topology ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S]
  {K : Matrix S S ℝ} {R : ℝ} {v u : S → ℝ}

theorem spectrum_bound (nn : NN K) (hv : ∀ i, 0 < v i) (he : K *ᵥ v ≤ R • v)
    {z : ℂ} (hz : z ∈ spectrum ℂ (K.map Complex.ofReal)) : ‖z‖ ≤ R := by
  rw [←Matrix.spectrum_toLin'] at hz
  obtain ⟨x,hx,hn⟩ := (End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun i => ‖x i‖ / v i) ⟨j,mem_univ _⟩
  let c := ‖x i‖ / v i
  have hc : 0 < c := (div_pos (norm_pos_iff.mpr hj) (hv j)).trans_le (hm j (mem_univ _))
  have hi := congrFun (End.mem_eigenspace_iff.mp hx) i
  rw [Matrix.toLin'_apply,Pi.smul_apply,smul_eq_mul] at hi
  have hh : c * v i = ‖x i‖ := div_mul_cancel₀ _ (hv i).ne'
  apply (mul_le_mul_iff_left₀ (mul_pos hc (hv i))).mp
  calc
    ‖z‖ * (c * v i) = ‖((K.map Complex.ofReal) *ᵥ x) i‖ := by rw [hh,hi,norm_mul]
    _ ≤ (K *ᵥ (c • v)) i := by
      rw [mulVec,dotProduct]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun k _ => ?_
      dsimp only
      rw [Matrix.map_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn i k)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv k)).mp (hm k (mem_univ _))) (nn _ _)
    _ ≤ R * (c * v i) := by
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm R]
      exact mul_le_mul_of_nonneg_left (he i) hc.le

theorem positive_radius [Nonempty S] (nn : NN K) (hr : 0 ≤ R) (hv : ∀ i, 0 < v i)
    (he : K *ᵥ v = R • v) : radius K = R := by
  have hz : (R:ℂ) ∈ spectrum ℂ (K.map Complex.ofReal) := by
    rw [←Matrix.spectrum_toLin']
    apply End.HasEigenvalue.mem_spectrum
    apply End.hasEigenvalue_of_hasEigenvector (x:=fun i => (v i:ℂ))
    refine ⟨End.mem_eigenspace_iff.mpr ?_,?_⟩
    · funext i
      simpa [Matrix.toLin'_apply,mulVec,dotProduct] using congrArg Complex.ofReal (congrFun he i)
    intro h
    obtain ⟨i⟩ := ‹Nonempty S›
    simpa [(hv i).ne'] using congrFun h i
  have hh : spectralRadius ℂ (K.map Complex.ofReal) = ENNReal.ofReal R := by
    rw [spectralRadius]
    apply le_antisymm
    · refine iSup₂_le fun z h => ?_
      rw [ENNReal.coe_nnreal_eq]
      exact ENNReal.ofReal_le_ofReal (spectrum_bound nn hv he.le h)
    refine le_iSup₂_of_le (R:ℂ) hz ?_
    rw [ENNReal.coe_nnreal_eq]
    simp [Real.norm_eq_abs,abs_of_nonneg hr]
  rw [radius,hh,ENNReal.toReal_ofReal hr]

theorem eigen_power (he : K *ᵥ v = R • v) (n : ℕ) : K ^ n *ᵥ v = R ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',←mulVec_mulVec,ih,mulVec_smul,he,←MulAction.mul_smul,pow_succ]

theorem eigen_growth (nn : NN K) (hr : 0 < R) (hv : ∀ i, 0 < v i)
    (he : K *ᵥ v = R • v) (hu : 0 ≤ u) (hs : ∃ i, 0 < u i) :
    (∀ n, 0 < survival K u n) ∧
    Tendsto (fun n : ℕ => log (survival K u n) / n) atTop (𝓝 (log R)) := by
  obtain ⟨i,hi⟩ := hs
  have hp : 0 < u ⬝ᵥ v := sum_pos' (fun j _ => mul_nonneg (hu _) (hv _).le)
    ⟨i,mem_univ _,mul_pos hi (hv _)⟩
  obtain ⟨c,hc,h⟩ := finite_bound v
  obtain ⟨C,hC,h'⟩ := finite_ratio (fun _ => 1) hv
  have lo (n : ℕ) : (u ⬝ᵥ v / c) * R ^ n ≤ survival K u n := by
    have hh := monotone_vec (pow_nn nn n) (show v ≤ c • (1:S → ℝ) from fun j => by simpa using h j)
    rw [mulVec_smul,eigen_power he] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm _ (R ^ n),mul_comm _ c,←smul_eq_mul,
      ←dotProduct_smul,survival,←smul_eq_mul,←dotProduct_smul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hh j) (hu _)
  have up (n : ℕ) : survival K u n ≤ (C * (u ⬝ᵥ v)) * R ^ n := by
    have hh := monotone_vec (pow_nn nn n) (show (1:S → ℝ) ≤ C • v from h')
    rw [mulVec_smul,eigen_power he] at hh
    rw [mul_comm _ (R ^ n),mul_left_comm,←smul_eq_mul,←smul_eq_mul (R ^ n),
      ←dotProduct_smul,←dotProduct_smul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hh j) (hu _)
  exact ⟨fun n => (mul_pos (div_pos hp hc) (pow_pos hr n)).trans_le (lo n),
    log_squeeze (m:=0) hr (div_pos hp hc) (mul_pos hC hp) one_pos lo (fun n => by simpa using up n)⟩

end RenewableSelfRevision.Sparse
