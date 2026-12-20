import RenewableSelfRevision.Response.Sketch

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open scoped RealInnerProductSpace
open Module
variable {E F W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def spectrum {ι : Type*} [Fintype ι] {K : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ K) (s : ι → ℝ) : E →L[ℝ] E :=
  ∑ i, s i • (InnerProductSpace.toDual ℝ E (b i : E)).smulRight (b i : E)

theorem shrink {ι : Type*} [Fintype ι] {K : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ K) (s : ι → ℝ) (d : ℝ) :
    spectrum b s - spectrum b (fun i => s i-d) = d • K.starProjection := by
  rw [spectrum,spectrum,←sum_sub_distrib]
  simp only [sub_smul,sub_sub_cancel,←Finset.smul_sum]
  congr 1
  ext x
  have hh := congrArg (K.subtypeL) (b.sum_repr (K.orthogonalProjection x))
  rw [map_sum] at hh
  simp only [map_smul,b.repr_apply_apply,Submodule.inner_orthogonalProjection_eq_of_mem_left] at hh
  rw [ContinuousLinearMap.sum_apply]
  exact hh

inductive Stream (ℓ : ℕ) : (E →L[ℝ] E) → (E →L[ℝ] E) → Prop
  | start : Stream ℓ 0 0
  | insert {A B} (h : Stream ℓ A B) (R : E →L[ℝ] E) : Stream ℓ (A+R) (B+R)
  | compress {A B C} (h : Stream ℓ A B) {K : Submodule ℝ E}
      (hk : ℓ ≤ finrank ℝ K) {d : ℝ} (hd : 0 ≤ d)
      (hs : B-C = d • K.starProjection) : Stream ℓ A C

variable {ℓ : ℕ} {A B : E →L[ℝ] E}

theorem reduce {ι : Type*} [Fintype ι] {K : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ K) (s : ι → ℝ)
    (h : Stream ℓ A (spectrum b s)) (hk : ℓ ≤ Fintype.card ι)
    {d : ℝ} (hd : 0 ≤ d) :
    Stream ℓ A (spectrum b (fun i => s i-d)) := by
  have he : finrank ℝ K = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  exact h.compress (he.symm ▸ hk) hd (shrink b s d)

theorem Stream.loss (h : Stream ℓ A B) :
    (ℓ:ℝ)*‖A-B‖ ≤ tr (A-B) := by
  induction h with
  | start => simp
  | insert h R ih => rwa [add_sub_add_right_eq_sub]
  | @compress A B C h K hk d hd hs ih =>
    have hn : ‖K.starProjection‖ ≤ 1 := K.starProjection.opNorm_le_bound zero_le_one
      (fun x => by simpa using K.norm_starProjection_apply_le x)
    have hw : ‖B-C‖ ≤ d := by
      rw [hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
      exact mul_le_of_le_one_right hd hn
    have hu : (ℓ:ℝ)*‖B-C‖ ≤ tr (B-C) := by
      refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
      rw [hs,map_smul,smul_eq_mul,trace_projection,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hd
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub A B C)
      (Nat.cast_nonneg ℓ)).trans ?_
    rw [mul_add]
    exact (add_le_add ih hu).trans_eq (by rw [← map_add,sub_add_sub_cancel])

theorem covariance (X R : E →L[ℝ] F) (Y : E →L[ℝ] W)
    (h : Stream ℓ (gram X) (gram Y)) {k : ℕ} (hk : k < ℓ)
    (hr : finrank ℝ (LinearMap.range R.toLinearMap) ≤ k) :
    ‖gram X - gram Y‖ ≤ frobSq (X-R) / (ℓ-k:ℝ) := by
  have ht := h.loss.trans (tail_charge X R Y hr)
  have he : (k:ℝ) < ℓ := by exact_mod_cast hk
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem measured_covariance (J U R : E →L[ℝ] F) (B : E →L[ℝ] W)
    (h : Stream ℓ (gram (J+U)) (gram B)) {k : ℕ} (hk : k < ℓ)
    (hr : finrank ℝ (LinearMap.range R.toLinearMap) ≤ k) :
    ‖gram J - gram B‖ ≤
      frobSq (J+U-R)/(ℓ-k:ℝ)+2*‖J‖*‖U‖+‖U‖^2 := by
  rw [add_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gram (J+U)) _).trans ?_
  rw [norm_sub_rev (gram J),add_comm]
  exact add_le_add (covariance _ _ _ h hk hr) (perturb_gram _ _)


theorem real_dual (x y : E) : InnerProductSpace.toDual ℝ E x y = ⟪x,y⟫ := rfl

theorem rows {ι : Type*} [Fintype ι] (J : E →L[ℝ] F) (b : OrthonormalBasis ι ℝ F) :
    gram J = ∑ i, (InnerProductSpace.toDual ℝ E (ContinuousLinearMap.adjoint J (b i))).smulRight
      (ContinuousLinearMap.adjoint J (b i)) := by
  ext x
  have hh := congrArg (ContinuousLinearMap.adjoint J) (b.sum_repr (J x))
  rw [map_sum] at hh
  simp only [map_smul,b.repr_apply_apply] at hh
  rw [ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply,real_dual,
    ContinuousLinearMap.adjoint_inner_left]
  exact hh.symm

theorem singular_rows {ι : Type*} [Fintype ι] {K : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ K) (s : ι → ℝ)
    (J : E →L[ℝ] F) (c : OrthonormalBasis ι ℝ F)
    (h : ∀ i, ContinuousLinearMap.adjoint J (c i) = s i • (b i:E)) :
    gram J = spectrum b (fun i => (s i)^2) := by
  rw [rows J c,spectrum]
  refine sum_congr rfl fun i _ => ?_
  rw [h]
  ext x
  simp only [ContinuousLinearMap.smulRight_apply,real_dual,
    ContinuousLinearMap.smul_apply,real_inner_smul_left,smul_smul]
  congr 1
  ring

theorem fd_step {ι : Type*} [Fintype ι] {K : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ K) (s : ι → ℝ)
    (J B : E →L[ℝ] F) (c v : OrthonormalBasis ι ℝ F)
    (hj : ∀ i, ContinuousLinearMap.adjoint J (c i) = s i • (b i:E))
    {d : ℝ} (hd : 0 ≤ d) (hs : ∀ i, d ≤ (s i)^2)
    (hb : ∀ i, ContinuousLinearMap.adjoint B (v i) = √((s i)^2-d) • (b i:E))
    (h : Stream ℓ A (gram J)) (hk : ℓ ≤ Fintype.card ι) :
    Stream ℓ A (gram B) := by
  rw [singular_rows b s J c hj] at h
  rw [singular_rows b _ B v hb]
  simp only [sq_sqrt (sub_nonneg.mpr (hs _))]
  exact reduce b _ h hk hd

end RenewableSelfRevision.Response

