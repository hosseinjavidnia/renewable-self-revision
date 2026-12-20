import RenewableSelfRevision.Sparse.Response
import RenewableSelfRevision.Sparse.Primitive

/-! A killed primitive reference law. The transformed request matrix
is not required to be substochastic. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real Asymptotics
open scoped Classical Topology Pointwise ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S]
  (K H : Matrix S S ℝ) {v l : S → ℝ} {R : ℝ}

theorem scale_radius (A : Matrix S S ℂ) (r : ℂˣ) :
    spectralRadius ℂ (r • A) = ENNReal.ofReal ‖(r:ℂ)‖ * spectralRadius ℂ A := by
  have he (z : ℂ) : (↑‖r • z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖(r:ℂ)‖ * ↑‖z‖₊ := by
    rw [ENNReal.coe_nnreal_eq,ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal ‖(r:ℂ) * z‖ = _
    rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  rw [spectralRadius,spectralRadius,spectrum.unit_smul_eq_smul,ENNReal.mul_iSup]
  simp only [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hz
    exact le_iSup₂_of_le y hy (he y).le
  refine iSup₂_le fun z hz => ?_
  exact le_iSup₂_of_le (r • z) (Set.mem_smul_set.mpr ⟨z,hz,rfl⟩) (he z).ge

theorem transform_radius (hr : 0 < R) (hv : ∀ i, 0 < v i) :
    radius (transform K R v) = radius K / R := by
  let D : (Matrix S S ℂ)ˣ := {
    val := Matrix.diagonal fun i => (v i:ℂ)
    inv := Matrix.diagonal fun i => (v i:ℂ)⁻¹
    val_inv := by
      rw [Matrix.diagonal_mul_diagonal]
      simp [fun i => (hv i).ne']
    inv_val := by
      rw [Matrix.diagonal_mul_diagonal]
      simp [fun i => (hv i).ne'] }
  let r : ℂˣ := Units.mk0 ((R⁻¹:ℝ):ℂ) (by simp [hr.ne'])
  have he : (transform K R v).map Complex.ofReal =
      r • ((D⁻¹ : (Matrix S S ℂ)ˣ).val * K.map Complex.ofReal * (D : Matrix S S ℂ)) := by
    ext i j
    change ((K i j * v j / (R * v i):ℝ):ℂ) = ((R⁻¹:ℝ):ℂ) *
      ((Matrix.diagonal (fun i => (v i:ℂ)⁻¹) * K.map Complex.ofReal *
        Matrix.diagonal (fun i => (v i:ℂ))) i j)
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.map_apply]
    push_cast
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [radius,he,scale_radius,spectralRadius,spectrum.units_conjugate',←spectralRadius,
    ENNReal.toReal_mul,show ‖(r:ℂ)‖ = R⁻¹ by
      simp [r,Real.norm_eq_abs,abs_of_pos hr],ENNReal.toReal_ofReal (inv_pos.mpr hr).le,
    mul_comm,←div_eq_mul_inv]
  rfl

omit [Fintype S] [DecidableEq S] in
theorem transform_mix (p : ℝ) (v : S → ℝ) (R : ℝ) :
    transform (mix K H p) R v = mix (transform K R v) (transform H R v) p := by
  ext i j
  simp only [transform,Matrix.of_apply,mix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

variable {K} [Nonempty S]

theorem killed_sparse (p : Pair K R v l) (nn : NN K) (hp : Primitive K) :
    (fun t : ℝ => -log (radius (mix K H t) / R) -
      prediction (transform K R v) (transform H R v) (l*v) t) =O[𝓝 0] (fun t => t^3) := by
  have hh := sparse (transform H R v) (p.stochastic nn) (p.mixing nn hp)
  simpa only [←transform_mix,transform_radius _ p.pos p.right] using hh

omit [DecidableEq S] [Nonempty S] in
theorem untransform {w : S → ℝ} {a : ℝ} (hr : 0 < R) (hv : ∀ i, 0 < v i)
    (he : transform K R v *ᵥ w = a • w) : K *ᵥ (v * w) = (R*a) • (v*w) := by
  funext i
  have hh := congrFun he i
  simp only [transform,mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,
    div_mul_eq_mul_div,←sum_div,mul_assoc] at hh
  rw [div_eq_iff (mul_pos hr (hv _)).ne'] at hh
  simp only [mulVec,dotProduct,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hh]
  ring

theorem killed_growth (p : Pair K R v l) (nn : NN K) (hp : Primitive K) (hh : NN H) :
    ∀ᶠ t in 𝓝[≥] 0, ∀ u : S → ℝ, 0 ≤ u → (∃ i, 0 < u i) →
      (∀ n, 0 < survival (mix K H t) u n) ∧
      Tendsto (fun n : ℕ => log (survival (mix K H t) u n) / n) atTop
        (𝓝 (log (radius (mix K H t)))) := by
  obtain ⟨w,f,_,_,_,_,_,_,_,he⟩ := response (transform H R v) (p.stochastic nn) (p.mixing nn hp)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))] with t ht ht0 ht1
  intro u hu hs
  rw [←transform_mix] at ht
  have hm := mix_nn nn hh ht0 ht1.le
  have e := untransform p.pos p.right ht.2.2.1
  have hpos := mul_pos p.pos ht.2.1
  have hv : ∀ i, 0 < (v * w t) i := fun i => mul_pos (p.right _) (ht.1 _)
  rw [positive_radius hm hpos.le hv e]
  exact eigen_growth hm hpos hv e hu hs

end RenewableSelfRevision.Sparse
