import RenewableSelfRevision.Sparse.Powers

/-! Enter a chosen component via any one positive path, then use its
right eigenvector. There is no assumption of aperiodicity. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {u v : S → ℝ}
  {R : ℝ}

theorem subvector (nn : NN K) (hr : 0 ≤ R) (he : R • v ≤ K *ᵥ v) (n : ℕ) :
    R ^ n • v ≤ K ^ n *ᵥ v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,←smul_smul,pow_succ',←mulVec_mulVec]
    refine le_trans ?_ (monotone_vec nn ih)
    rw [mulVec_smul]
    exact fun i => mul_le_mul_of_nonneg_left (he i) (pow_nonneg hr n)

omit [DecidableEq S] in
theorem subvector_on (nn : NN K) (i : S) :
    ∃ v : S → ℝ, 0 ≤ v ∧ 0 < v i ∧ root K i • v ≤ K *ᵥ v := by
  obtain ⟨w,_,hw,_,he,_⟩ := vectors nn
  let v := fun j => if j ∈ component K i then w j else 0
  have hn : 0 ≤ v := by
    intro j
    simp [v]
    split; exact (hw _).le; exact le_rfl
  refine ⟨v,hn,by simpa [v,self_mem] using hw i,fun j => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hj : j ∈ component K i
  · have hh := he j
    rw [component_eq hj,root_eq hj] at hh
    have hu : v j = w j := if_pos hj
    rw [hu,←hh]
    exact le_of_eq (by simp [rowSum,mulVec,dotProduct,v,mul_ite])
  rw [show v j = 0 from if_neg hj,mul_zero]
  exact vec_nn nn hn _

theorem enter (nn : NN K) (hu : 0 ≤ u) (hv : 0 ≤ v) {i : S}
    (hi : active K u i) (hp : 0 < v i) : ∃ m : ℕ, 0 < u ⬝ᵥ ((K ^ m) *ᵥ v) := by
  obtain ⟨j,hj,h⟩ := hi
  obtain ⟨m,hm⟩ := reach_pos nn h
  refine ⟨m,sum_pos' (fun s _ => mul_nonneg (hu _) (vec_nn (pow_nn nn _) hv _))
    ⟨j,mem_univ _,mul_pos hj ?_⟩⟩
  exact sum_pos' (fun s _ => mul_nonneg (pow_nn nn _ _ _) (hv _))
    ⟨i,mem_univ _,mul_pos hm hp⟩

theorem exponential_lower (nn : NN K) (hu : 0 ≤ u) (hp : 0 < peak K u) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * peak K u ^ n ≤ survival K u n := by
  obtain ⟨i,hi,hr⟩ := peak_pos hp
  obtain ⟨v,hv,hp',he⟩ := subvector_on nn i
  rw [hr] at he
  obtain ⟨m,hm⟩ := enter nn hu hv hi hp'
  obtain ⟨C,hc,hb⟩ := finite_bound ((K ^ m) *ᵥ v)
  have hh : (K ^ m) *ᵥ v ≤ C • (1 : S → ℝ) := fun j => by simpa using hb j
  refine ⟨(u ⬝ᵥ ((K ^ m) *ᵥ v)) / C,div_pos hm hc,fun n => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]
  have h : (peak K u ^ n) • ((K ^ m) *ᵥ v) ≤ C • ((K ^ n) *ᵥ 1) := by
    rw [←mulVec_smul,←mulVec_smul]
    apply (monotone_vec (pow_nn nn m) (subvector nn hp.le he n)).trans
    rw [mulVec_mulVec,←pow_add,add_comm,pow_add,←mulVec_mulVec]
    exact monotone_vec (pow_nn nn n) hh
  rw [survival,dotProduct,dotProduct,sum_mul,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc,mul_comm _ (peak K u ^ n),mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (h j) (hu _)

end RenewableSelfRevision.Sparse
