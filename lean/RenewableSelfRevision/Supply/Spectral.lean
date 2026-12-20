import RenewableSelfRevision.Sparse.Growth

/-! A Collatz test on the accessible part of any finite nonnegative
matrix. The upper test uses no irreducibility or interior slack. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse
open scoped Classical
variable {S : Type*} [Fintype S] {K : Matrix S S ℝ} {u v w : S → ℝ} {r b : ℝ}

abbrev rho (K : Matrix S S ℝ) := peak K 1

omit [Fintype S] in
theorem full (K : Matrix S S ℝ) (i : S) : active K 1 i := ⟨i,one_pos,.refl⟩

theorem comparison (nn : NN K) (hp : ∀ i, 0 < v i)
    (hu : ∀ i, active K u i → (K *ᵥ v) i ≤ b*v i)
    (hl : ∀ i, active K u i → r*w i ≤ (K *ᵥ w) i)
    (hw : ∃ i, active K u i ∧ 0 < w i) : r ≤ b := by
  obtain ⟨i,hi,hw⟩ := hw
  let A := univ.filter (active K u)
  have he (j) : j ∈ A ↔ active K u j := by simp [A]
  obtain ⟨j,hj,hmax⟩ := exists_max_image A (fun j => w j / v j) ⟨i,(he _).mpr hi⟩
  let c := w j / v j
  have hc : 0 < c := (div_pos hw (hp i)).trans_le (hmax _ ((he _).mpr hi))
  have ha := (he _).mp hj
  have eq : c*v j = w j := div_mul_cancel₀ _ (hp _).ne'
  apply le_of_mul_le_mul_right _ (show 0 < w j by rw [←eq]; exact mul_pos hc (hp _))
  calc
    _ ≤ _ := hl _ ha
    _ ≤ c * (K *ᵥ v) j := by
      rw [mulVec,dotProduct,mulVec,dotProduct,mul_sum]
      apply sum_le_sum
      intro k _
      rw [mul_left_comm]
      rcases (nn j k).eq_or_lt with hz|hh
      · simp [←hz]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hp k)).mp
        (hmax _ ((he _).mpr (active_next ha (.single hh))))) hh.le
    _ ≤ c * (b*v j) := mul_le_mul_of_nonneg_left (hu _ ha) hc.le
    _ = b*w j := by rw [mul_left_comm,eq]

theorem upper (nn : NN K) (hp : ∀ i, 0 < v i) (hb : 0 ≤ b)
    (hu : ∀ i, active K u i → (K *ᵥ v) i ≤ b*v i) : peak K u ≤ b := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := peak_pos (hb.trans_lt h)
  obtain ⟨w,_,hw,hl⟩ := subvector_on nn i
  rw [←he] at h
  exact h.not_ge (comparison nn hp hu (w:=w) (fun j _ => hl j) ⟨i,hi,hw⟩)

theorem majorant (nn : NN K) (hr : peak K u < r) :
    ∃ v : S → ℝ, (∀ i, 0 < v i) ∧ ∀ i, active K u i → (K *ᵥ v) i ≤ r*v i := by
  obtain ⟨w,_,hw,_,he,_⟩ := vectors nn
  let d := r-peak K u
  have hd : 0 < d := sub_pos.mpr hr
  obtain ⟨c,hc,hb⟩ := finite_ratio (K *ᵥ w) (fun i => mul_pos hd (hw i))
  let x := max 1 c
  have hx : 1 ≤ x := le_max_left _ _
  have hx' := one_pos.trans_le hx
  refine ⟨fun i => w i*x^height K i,fun i => mul_pos (hw i) (pow_pos hx' _),?_⟩
  intro i hi
  calc
    _ ≤ rowSum K (component K i) w i * x ^ height K i +
          (K *ᵥ w) i * x ^ (height K i-1) := by
      rw [rowSum,mulVec,mulVec,dotProduct,dotProduct,sum_mul,sum_mul,←sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      dsimp only
      rw [←mul_assoc]
      have h := mul_nonneg (nn i j) (hw j).le
      by_cases hj : j ∈ component K i
      · rw [if_pos hj,height_eq hj]
        exact le_add_of_nonneg_right (mul_nonneg h (pow_nonneg hx'.le _))
      rw [if_neg hj,zero_mul,zero_add]
      rcases (nn i j).eq_or_lt with hz|hh
      · simp [←hz]
      have ht := height_lt (show reach K i j from .single hh) hj
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) h
    _ ≤ peak K u * w i * x ^ height K i + x * (d*w i) * x ^ (height K i-1) := by
      rw [he]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (root_le hi) (hw i).le) (pow_nonneg hx'.le _))
        (mul_le_mul_of_nonneg_right ((hb i).trans (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (mul_pos hd (hw i)).le)) (pow_nonneg hx'.le _))
    _ = _ := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (height_pos K i).ne'
      dsimp only
      rw [hk,Nat.succ_sub_one,pow_succ]
      dsimp only [d]
      ring

theorem lower (nn : NN K) (hp : ∃ i, active K u i ∧ 0 < w i)
    (hl : ∀ i, active K u i → r*w i ≤ (K *ᵥ w) i) : r ≤ peak K u := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨v,hv,he⟩ := majorant nn hb
  exact hb'.not_ge (comparison nn hv he hl hp)

theorem sub (nn : NN K) (hp : ∃ i, 0 < w i) (hl : r • w ≤ K *ᵥ w) : r ≤ rho K :=
  lower nn (hp.imp fun i hi => ⟨full _ i,hi⟩) (fun i _ => hl i)

theorem sup (nn : NN K) (hp : ∀ i, 0 < v i) (hb : 0 ≤ b) (hu : K *ᵥ v ≤ b • v) :
    rho K ≤ b := upper nn hp hb (fun i _ => hu i)

theorem monotone {M : Matrix S S ℝ} (nn : NN K) (hm : ∀ i j, K i j ≤ M i j) : rho K ≤ rho M := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨v,hv,hu⟩ := majorant (K:=M) (fun i j => (nn i j).trans (hm i j)) hb
  exact sup nn hv ((peak_nn _ _).trans hb.le) fun i => le_trans
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm i j) (hv j).le) (hu i (full _ _))

end RenewableSelfRevision.Supply
