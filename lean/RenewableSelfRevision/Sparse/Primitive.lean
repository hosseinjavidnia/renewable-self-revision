import RenewableSelfRevision.Sparse.Conjugate

noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {K : Matrix S S ℝ} {R : ℝ} {v l u : S → ℝ}

theorem Pair.rank_one (p : Pair K R v l) (nn : NN K) (hp : Primitive K) (i j : S) :
    Tendsto (fun n : ℕ => (K ^ n) i j / R ^ n) atTop (𝓝 (v i * l j)) := by
  have ht := ((p.mixing nn hp).limit i j).mul_const (v i / v j)
  have := p.right j
  rw [Pi.mul_apply,show l j * v j * (v i / v j) = v i * l j by field_simp] at ht
  apply ht.congr
  intro n
  rw [transform_power p.pos p.right]
  have hi := p.right i
  field_simp

theorem Pair.sandwich (p : Pair K R v l) (nn : NN K) (hp : Primitive K) (u c : S → ℝ) :
    Tendsto (fun n : ℕ => u ⬝ᵥ ((K ^ n) *ᵥ c) / R ^ n)
      atTop (𝓝 ((u ⬝ᵥ v) * (l ⬝ᵥ c))) := by
  have ht := tendsto_finset_sum univ (fun i _ =>
    (tendsto_finset_sum univ (fun j _ => (p.rank_one nn hp i j).mul_const (c j))).const_mul (u i))
  have he : (∑ i, u i * ∑ j, v i * l j * c j) = (u ⬝ᵥ v) * (l ⬝ᵥ c) := by
    simp only [dotProduct,mul_assoc,←mul_sum,sum_mul]
  rw [he] at ht
  apply ht.congr
  intro n
  simp only [dotProduct,mulVec,sum_div,mul_sum,div_mul_eq_mul_div,←mul_div_assoc]

def test (K : Matrix S S ℝ) (u c : S → ℝ) (n : ℕ) :=
  u ⬝ᵥ ((K ^ n) *ᵥ c) / survival K u n

theorem terminal_test (nn : NN K) (hp : Primitive K) (hu : 0 ≤ u) (hs : ∃ i, 0 < u i) :
    ∃ v l, Pair K (radius K) v l ∧
      (∀ n, 0 < survival K u n) ∧
      ∀ c : S → ℝ, Tendsto (test K u c) atTop (𝓝 ((l ⬝ᵥ c) / (l ⬝ᵥ 1))) := by
  obtain ⟨i,hi⟩ := hs
  haveI : Nonempty S := ⟨i⟩
  obtain ⟨v,l,p⟩ := primitive_pair nn hp
  have hv : 0 < u ⬝ᵥ v := sum_pos' (fun j _ => mul_nonneg (hu _) (p.right _).le)
    ⟨i,mem_univ _,mul_pos hi (p.right _)⟩
  have hl : 0 < l ⬝ᵥ (1:S → ℝ) := sum_pos (fun j _ => mul_pos (p.left _) one_pos) univ_nonempty
  have h := p.sandwich nn hp u 1
  refine ⟨v,l,p,fun n => ?_,fun c => ?_⟩
  · have hq := ((p.stochastic nn).power n).total i
    have hh : ∃ j, 0 < (K ^ n) i j := by
      by_contra! hz
      have hh : ∑ j, (transform K (radius K) v ^ n) i j = 0 := by
        refine sum_eq_zero fun j _ => ?_
        rw [transform_power p.pos p.right,(hz j).antisymm (pow_nn nn n _ _),zero_mul,zero_div]
      exact zero_ne_one (hh.symm.trans hq)
    obtain ⟨j,hj⟩ := hh
    refine sum_pos' (fun s _ => mul_nonneg (hu _) (vec_nn (pow_nn nn n) (u:=1)
      (fun _ => one_pos.le) _)) ⟨i,mem_univ _,mul_pos hi ?_⟩
    exact sum_pos' (fun _ _ => mul_nonneg (pow_nn nn n _ _) one_pos.le)
      ⟨j,mem_univ _,mul_pos hj one_pos⟩
  have ht := (p.sandwich nn hp u c).div h (mul_pos hv hl).ne'
  rw [mul_div_mul_left _ _ hv.ne'] at ht
  apply ht.congr
  intro n
  exact div_div_div_cancel_right₀ (pow_pos p.pos n).ne' _ _

end RenewableSelfRevision.Sparse
