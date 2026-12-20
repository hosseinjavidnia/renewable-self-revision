import RenewableSelfRevision.Sparse.Powers

/-! A triangular comparison.  Every transition to another component
strictly decreases the number of reachable vertices. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation
open scoped Classical
variable {S : Type*} [Fintype S] {K : Matrix S S ℝ} {u v : S → ℝ}
  {R C X : ℝ}

theorem power_step (hx : 1 ≤ X) (hc : 0 ≤ C) (m : ℕ) (hm : 0 < m) :
    X ^ m + C * X ^ (m-1) ≤ (X+C)^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one,pow_succ',pow_succ',←add_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_pos.le.trans hx)
    (le_add_of_nonneg_right hc) _) (add_nonneg (one_pos.le.trans hx) hc)

theorem weighted_step (nn : NN K) (hv : ∀ i, 0 < v i)
    (e : ∀ i, rowSum K (component K i) v i = root K i * v i)
    (hx : 1 ≤ X) (hc : 0 ≤ C) (hp : 0 ≤ R) (i : S)
    (hi : root K i ≤ R) (hb : (K *ᵥ v) i ≤ C * (R * v i)) :
    ∑ j, K i j * (v j * X ^ height K j) ≤ R * (v i * (X+C)^height K i) := by
  have hn := one_pos.le.trans hx
  calc
    _ ≤ rowSum K (component K i) v i * X ^ height K i +
          (K *ᵥ v) i * X ^ (height K i - 1) := by
      rw [rowSum,mulVec,dotProduct,sum_mul,sum_mul,←sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      dsimp only
      rw [←mul_assoc]
      have h := mul_nonneg (nn i j) (hv j).le
      by_cases hj : j ∈ component K i
      · rw [if_pos hj,height_eq hj]
        exact le_add_of_nonneg_right (mul_nonneg h (pow_nonneg hn _))
      rw [if_neg hj,zero_mul,zero_add]
      rcases (nn i j).eq_or_lt with hz|hh
      · simp [←hz]
      have ht := height_lt (show reach K i j from .single hh) hj
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) h
    _ ≤ R * v i * X ^ height K i + C * (R * v i) * X ^ (height K i - 1) := by
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hi (hv _).le) (pow_nonneg hn _))
        (mul_le_mul_of_nonneg_right hb (pow_nonneg hn _))
    _ = R * v i * (X ^ height K i + C * X ^ (height K i - 1)) := by ring
    _ ≤ _ := by
      rw [←mul_assoc R (v i)]
      exact mul_le_mul_of_nonneg_left (power_step hx hc _ (height_pos K i))
        (mul_nonneg hp (hv _).le)

variable [DecidableEq S]

theorem upper_rows (nn : NN K) (hv : ∀ i, 0 < v i)
    (e : ∀ i, rowSum K (component K i) v i = root K i * v i)
    (hp : 0 < peak K u) (hc : 0 < C) (hb : ∀ i, (K *ᵥ v) i ≤ C * (peak K u * v i))
    {M : ℝ} (hm : 0 < M) (hi : ∀ i, 1 ≤ M * v i)
    (n : ℕ) (i : S) (ha : active K u i) :
    ((K ^ n) *ᵥ 1) i ≤ M * peak K u ^ n * (v i * (1+C*n)^height K i) := by
  induction n generalizing i with
  | zero => simpa using hi i
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec]
    calc
      _ ≤ M * peak K u ^ n * ∑ j, K i j * (v j * (1+C*n)^height K j) := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        dsimp only
        rw [mul_left_comm (M * _)]
        rcases (nn i j).eq_or_lt with hz|hh
        · simp [←hz]
        exact mul_le_mul_of_nonneg_left (ih j (active_next ha (.single hh))) hh.le
      _ ≤ M * peak K u ^ n * (peak K u * (v i * (1+C*n+C)^height K i)) :=
        mul_le_mul_of_nonneg_left
          (weighted_step nn hv e (le_add_of_nonneg_right (by positivity)) hc.le hp.le i
            (root_le ha) (hb i)) (by positivity)
      _ = _ := by
        rw [pow_succ,Nat.cast_succ,show 1+C*(n+1:ℝ) = 1+C*n+C by ring]
        ring

theorem polynomial_upper (nn : NN K) (hu : 0 ≤ u) (hp : 0 < peak K u) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ n : ℕ,
      survival K u n ≤ B * peak K u ^ n * (1+C*n)^Fintype.card S := by
  obtain ⟨v,_,hv,_,e,_⟩ := vectors nn
  obtain ⟨C,hc,hb⟩ := finite_ratio (K *ᵥ v) (fun i => mul_pos hp (hv i))
  obtain ⟨M,hm,hi⟩ := finite_ratio (fun _ => 1) hv
  have hnn : 0 ≤ u ⬝ᵥ v := sum_nonneg fun i _ => mul_nonneg (hu _) (hv _).le
  refine ⟨M * (1 + u ⬝ᵥ v),C,by positivity,hc,fun n => ?_⟩
  let A := M * peak K u ^ n
  let X := 1+C*n
  have hx : 1 ≤ X := le_add_of_nonneg_right (by positivity)
  have han : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ (u ⬝ᵥ v) * (A * X ^ Fintype.card S) := by
      rw [dotProduct,sum_mul]
      refine sum_le_sum fun i _ => ?_
      rcases (show 0 ≤ u i from hu _).eq_or_lt with hz|hh
      · simp [←hz]
      rw [mul_assoc,mul_left_comm (v i)]
      exact mul_le_mul_of_nonneg_left ((upper_rows nn hv e hp hc hb hm hi n i ⟨i,hh,.refl⟩).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hx (height_le K i)) (hv i).le) han)) hh.le
    _ ≤ (1 + u ⬝ᵥ v) * (A * X ^ Fintype.card S) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le)
        (mul_nonneg han (pow_nonneg (one_pos.le.trans hx) _))
    _ = _ := by dsimp [A,X]; ring

end RenewableSelfRevision.Sparse
