import RenewableSelfRevision.Sparse.Mixing

/-! Transform by a strictly positive right eigenvector. The same
diagonal change can be applied to a different kernel. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  (K : Matrix S S ℝ) (R : ℝ) (v l : S → ℝ)

def transform : Matrix S S ℝ := Matrix.of fun i j => K i j * v j / (R * v i)

structure Pair : Prop where
  pos : 0 < R
  right : ∀ i, 0 < v i
  left : ∀ i, 0 < l i
  eq : K *ᵥ v = R • v
  eq' : l ᵥ* K = R • l
  total : l ⬝ᵥ v = 1

variable {K R v l}

theorem primitive_pair [Nonempty S] (nn : NN K) (hp : Primitive K) :
    ∃ v l, Pair K (radius K) v l := by
  obtain ⟨m,hm,h⟩ := hp
  have hr := fun i j => pos_reach nn m (h i j)
  obtain ⟨v,l,hv,hl,he,hf⟩ := irreducible_vectors nn hr
  have hb : ∃ i j, edge K i j := by
    let i := Classical.arbitrary S
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h' := h i i
    rw [pow_succ,Matrix.mul_apply] at h'
    obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (fun j _ =>
      mul_nonneg (pow_nn nn k i j) (nn j i))).mp h'
    exact ⟨j,i,pos_of_mul_pos_right hj (pow_nn nn k i j)⟩
  have ht : 0 < l ⬝ᵥ v := sum_pos (fun i _ => mul_pos (hl _) (hv _)) univ_nonempty
  refine ⟨v,(l ⬝ᵥ v)⁻¹ • l,irreducible_positive nn hr hb,hv,
    fun i => mul_pos (inv_pos.mpr ht) (hl i),he,?_,?_⟩
  · rw [smul_vecMul,hf,smul_comm]
  rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ ht.ne']

omit [Fintype S] [DecidableEq S] in
theorem transform_nn (nn : NN K) (hr : 0 < R) (hv : ∀ i, 0 < v i) :
    NN (transform K R v) := fun i j =>
  div_nonneg (mul_nonneg (nn i j) (hv _).le) (mul_pos hr (hv _)).le

theorem transform_power (hr : 0 < R) (hv : ∀ i, 0 < v i) (n : ℕ) (i j : S) :
    (transform K R v ^ n) i j = (K ^ n) i j * v j / (R ^ n * v i) := by
  induction n generalizing i j with
  | zero =>
    by_cases h : i = j
    · simp [h,(hv _).ne']
    simp [h]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,pow_succ,Matrix.mul_apply,sum_mul,sum_div,pow_succ]
    refine sum_congr rfl fun k _ => ?_
    rw [ih,transform,Matrix.of_apply]
    have := hv k
    field_simp

omit [DecidableEq S] in
theorem Pair.stochastic (p : Pair K R v l) (nn : NN K) : Stochastic (transform K R v) := by
  refine ⟨transform_nn nn p.pos p.right,?_⟩
  funext i
  have h : ∑ j, K i j * v j = R * v i := congrFun p.eq i
  simp [mulVec,dotProduct,transform,←sum_div,h,(mul_pos p.pos (p.right i)).ne']

omit [DecidableEq S] in
theorem Pair.stationary (p : Pair K R v l) : (l * v) ᵥ* transform K R v = l * v := by
  funext j
  have h : ∑ i, l i * K i j = R * l j := congrFun p.eq' j
  change (∑ i, l i * v i * (K i j * v j / (R * v i))) = l j * v j
  trans (∑ i, l i * K i j) * v j / R
  · rw [sum_mul,sum_div]
    refine sum_congr rfl fun i _ => ?_
    have := p.right i
    field_simp
  rw [h]
  have := p.pos
  field_simp

theorem Pair.mixing (p : Pair K R v l) (nn : NN K) (hp : Primitive K) :
    Mixing (transform K R v) (l * v) := by
  apply primitive_mixing (p.stochastic nn) _ p.stationary p.total
  obtain ⟨m,hm,h⟩ := hp
  refine ⟨m,hm,fun i j => ?_⟩
  rw [transform_power p.pos p.right]
  exact div_pos (mul_pos (h _ _) (p.right _)) (mul_pos (pow_pos p.pos _) (p.right _))

end RenewableSelfRevision.Sparse
