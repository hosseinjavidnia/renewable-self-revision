import RenewableSelfRevision.Supply.KernelPole

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical PowerSeries
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
  {i j : S} {d : ℕ} {R r : ℝ} {v : S → ℝ}

theorem lower_pole (nn : NN K) (hd : 0 < d) (hr : 0 ≤ r) (hR : r < R)
    (hv : ∀ i, 0 < v i) (he : K *ᵥ v = r • v) (i j : S) :
    ∃ c, pole 0 (coefficients (unit K R ^ d) i j) c ∧ 0 ≤ c ∧ (i = j → 0 < c) := by
  have hp := hr.trans_lt hR
  let f (n : ℕ) := ((unit K R ^ d)^n) i j
  have hn (n) : 0 ≤ f n := by
    unfold f
    rw [←pow_mul,unit_power]
    exact div_nonneg (pow_nn nn _ _ _) (pow_pos hp _).le
  have hs : Summable f := by
    have hh := div_nonneg hr hp.le
    have ht := summable_geometric_of_lt_one (pow_nonneg hh d)
      (pow_lt_one₀ hh ((div_lt_one hp).mpr hR) hd.ne')
    refine Summable.of_nonneg_of_le hn ?_ (ht.mul_left (v i/v j))
    intro n
    have h : (K^(d*n)) i j * v j ≤ ((K^(d*n)) *ᵥ v) i :=
      single_le_sum (f:=fun a => (K^(d*n)) i a*v a)
        (fun a _ => mul_nonneg (pow_nn nn _ _ _) (hv a).le) (mem_univ j)
    rw [Supply.eigen_power he,Pi.smul_apply,smul_eq_mul] at h
    unfold f
    rw [←pow_mul,unit_power,←pow_mul,div_pow]
    have hj := hv j
    field_simp
    linarith
  refine ⟨_,pole.series hs.hasSum,tsum_nonneg hn,?_⟩
  rintro rfl
  exact hs.tsum_pos hn 0 (by simp [f])

def top (K : Matrix S S ℝ) (R : ℝ) (i : S) := if root K i = R then 1 else (0 : ℕ)

theorem diagonal_pole (nn : NN K) (hd : 0 < d) (hR : 0 < R)
    (hr : root K i ≤ R) (hp : root K i = R → period K i ∣ d) (j k : component K i) :
    ∃ c, pole (top K R i) (coefficients
      ((unit (block K (component K i)) R)^d) j k) c ∧ 0 ≤ c ∧ (j = k → 0 < c) := by
  let B := block K (component K i)
  haveI : Nonempty (component K i) := ⟨j⟩
  have hB : NN B := fun _ _ => nn _ _
  have hb : ∀ a b, reach B a b := Sparse.irreducible K i
  obtain ⟨v,_,hv,_,he,_⟩ := irreducible_vectors hB hb
  have heq : radius B = root K i := by unfold B root; congr 1
  rw [heq] at he
  unfold top
  split
  next h =>
    rw [h] at he
    apply top_pole hB hb hd hR hv he
    have heq : period B j = period K j.val := by simp [period,B,block_power nn]
    rw [heq,←period_eq nn j.property]
    exact hp h
  next h => exact lower_pole hB hd (root_nn K i) (hr.lt_of_ne h) hv he _ _

end RenewableSelfRevision.Supply
