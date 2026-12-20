import RenewableSelfRevision.Supply.Sampled

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical PowerSeries
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
  {i j : S} {d : ℕ} {R : ℝ} {v l : S → ℝ}

def coefficients (K : Matrix S S ℝ) (i j : S) := PowerSeries.mk (fun n : ℕ => (K^n) i j)
def unit (K : Matrix S S ℝ) (R : ℝ) := R⁻¹ • K

theorem unit_power (K : Matrix S S ℝ) (R : ℝ) (n : ℕ) (i j : S) :
    (unit K R ^ n) i j = (K^n) i j / R^n := by
  rw [unit,smul_pow,inv_pow,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem primitive_pole (nn : NN K) (hp : Primitive K) (h : Pair K R v l) (i j : S) :
    pole 1 (coefficients (unit K R) i j) (v i*l j) := by
  obtain ⟨C,q,hC,hq,hq',hu⟩ := h.mixing nn hp
  apply pole.steady
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hq hq').mul_left (C*(v i/v j)))
  intro n
  have hh := mul_le_mul_of_nonneg_right (hu n i j) (div_pos (h.right i) (h.right j)).le
  rw [←abs_of_pos (div_pos (h.right i) (h.right j)),←abs_mul,sub_mul,Pi.mul_apply,
    transform_power h.pos h.right] at hh
  have hi := h.right i
  have hj := h.right j
  have hR := h.pos
  rw [show (K^n) i j * v j / (R^n*v i) * (v i/v j) = (K^n) i j / R^n by field_simp,
      show l j * v j * (v i/v j) = v i * l j by field_simp,abs_of_pos (div_pos hi hj),
      mul_right_comm C] at hh
  rw [Real.norm_eq_abs,unit_power]
  exact hh

theorem top_pole (nn : NN K) (hr : ∀ i j, reach K i j) (hd : 0 < d)
    (hR : 0 < R) (hv : ∀ i, 0 < v i) (he : K *ᵥ v = R • v)
    (hp : period K i ∣ d) (j : S) :
    ∃ c, pole 1 (coefficients (unit K R ^ d) i j) c ∧ 0 ≤ c ∧ (i = j → 0 < c) := by
  by_cases hj : j ∈ component (K^d) i
  · let T := component (K^d) i
    let B := block (K^d) T
    haveI : Nonempty T := ⟨⟨i,self_mem _ _⟩⟩
    have hB : NN B := fun _ _ => pow_nn nn d _ _
    have ht := sampled_primitive nn hr hd hp
    obtain ⟨a,b,h⟩ := primitive_pair hB ht
    have hr' : radius B = R^d := sampled_radius nn hr hd hR.le hv he i
    let I : T := ⟨i,self_mem _ _⟩
    let J : T := ⟨j,hj⟩
    have hh := primitive_pole hB ht h I J
    have eq : coefficients (unit K R ^ d) i j = coefficients (unit B (radius B)) I J := by
      unfold coefficients
      congr 1
      ext n
      rw [hr',unit_power,←pow_mul,unit_power]
      unfold B T
      rw [block_power (pow_nn nn d),←pow_mul,←pow_mul]
    rw [eq]
    exact ⟨_,hh,(mul_pos (h.right _) (h.left _)).le,fun _ => mul_pos (h.right _) (h.left _)⟩
  have hz : coefficients (unit K R ^ d) i j = 0 := by
    ext n
    rw [coefficients,PowerSeries.coeff_mk,←pow_mul,unit_power,pow_mul K,map_zero]
    have hn : ((K^d)^n) i j ≤ 0 := by
      exact le_of_not_gt fun h => hj (sampled_closed nn hr hd (pos_reach (pow_nn nn d) n h))
    rw [le_antisymm hn (pow_nn (pow_nn nn d) n i j),zero_div]
  rw [hz]
  exact ⟨0,pole.zero _,le_rfl,fun he => False.elim (hj (he ▸ self_mem _ _))⟩

end RenewableSelfRevision.Supply
