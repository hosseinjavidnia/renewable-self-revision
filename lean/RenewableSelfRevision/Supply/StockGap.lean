import RenewableSelfRevision.Supply.Birth

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical

theorem strict_super {S : Type*} [Fintype S] [Nonempty S] {K : Matrix S S ℝ}
    {v : S → ℝ} {a : ℝ} (nn : NN K) (h : ∀ i j, reach K i j) (hp : ∀ i, 0 < v i)
    (hu : ∀ i, (K *ᵥ v) i ≤ a*v i) (hs : ∃ i, (K *ᵥ v) i < a*v i) : rho K < a := by
  obtain ⟨_,l,_,hl,_,he⟩ := irreducible nn h
  have hh : l ⬝ᵥ (K *ᵥ v) < l ⬝ᵥ (a • v) := by
    obtain ⟨i,hi⟩ := hs
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hu j) (hl j).le)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left hi (hl i)⟩
  rw [dotProduct_mulVec,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  exact lt_of_mul_lt_mul_right hh (sum_nonneg fun j _ => mul_nonneg (hl j).le (hp j).le)

variable {b u q v x : ℝ} {M : ℕ}

theorem bid_positive (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) (hx : 0 < x) : 0 < bid b u q v x := by
  rw [bid_eq _ _ _ _ hx.ne']
  exact mul_pos (add_pos (sub_pos.mpr hq.2) (mul_pos hq.1 hx))
    (add_pos (mul_pos (sub_pos.mpr hu.2) hb) (div_pos (mul_pos hu.1 hv) hx))

theorem stock_test (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) (hx : 1 ≤ x) (hx' : x ≤ v/b) (M : ℕ) :
    rho (stock b u q v M) < bid b u q v x := by
  have hx0 := one_pos.trans_le hx
  have ha := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  have ht (i : Bin M) :
      action b u q v M i.val (fun n => x^n) ≤ bid b u q v x * x^i.val ∧
      (i.val = M → 1 < x → action b u q v M i.val (fun n => x^n) < bid b u q v x * x^i.val) ∧
      (i.val = 0 → x = 1 → action b u q v M i.val (fun n => x^n) < bid b u q v x * x^i.val) := by
    rcases (Nat.zero_le i.val).eq_or_lt with hz|hi
    · simp only [←hz,action,receipt,if_true,pow_zero,zero_add,mul_one,bid_eq b u q v hx0.ne']
      have h1 : b ≤ (1-u)*b+u*v/x := by
        have h : b ≤ v/x := (le_div_iff₀ hx0).mpr (by rw [mul_comm]; exact (le_div_iff₀ hb).mp hx')
        rw [mul_div_assoc]
        nlinarith [hu.1]
      have h2 := mul_le_mul_of_nonneg_left h1
        (add_pos (sub_pos.mpr hq.2) (mul_pos hq.1 hx0)).le
      rw [mul_comm _ b] at h2
      refine ⟨le_trans ?_ h2,?_,?_⟩
      · exact mul_le_mul_of_nonneg_left (add_le_add_left
          (mul_le_mul_of_nonneg_left (by simpa using
            (pow_le_pow_right₀ hx (min_le_right M 1))) hq.1.le) _) hb.le
      · rintro rfl h
        simp
        exact lt_of_lt_of_le ((lt_mul_of_one_lt_right hb (by nlinarith [hq.1] : 1 < 1-q+q*x))) h2
      · intro _ h
        subst x
        simp
        exact profitable hu.1 hv
    · rw [action_pos _ _ _ _ hi (by omega),←geometric _ _ _ _ hx0 hi]
      refine ⟨?_,?_,fun h => False.elim (hi.ne' h)⟩
      · exact add_le_add_right (add_le_add_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (min_le_right _ _)) ha.le) _) _
      · intro he hh
        rw [he,min_eq_left (by omega)]
        exact add_lt_add_right (add_lt_add_left
          (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hh (Nat.lt_succ_self _)) ha) _) _
  apply strict_super (v:=fun i => x^i.val) (stock_nn hb hu hq (hb.trans hv) M)
    (stock_reach hb hu hq (hb.trans hv)) (fun _ => pow_pos hx0 _)
  · intro i
    rw [action_eq]
    exact (ht i).1
  rcases hx.eq_or_lt with hz|hh
  · exact ⟨0,by rw [action_eq]; exact (ht 0).2.2 rfl hz.symm⟩
  · exact ⟨⟨M,by omega⟩,by rw [action_eq]; exact (ht _).2.1 rfl hh⟩

theorem stock_shortage (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) (hd : q < demand b u v) :
    ∃ r, 0 < r ∧ r < ideal b u v ∧ ∀ M, rho (stock b u q v M) ≤ r := by
  have hi : 0 < ideal b u v := hb.trans (profitable hu.1 hv)
  have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  have he : birth b u q < debit u q v := by
    have h := (lt_div_iff₀ hi).mp hd
    unfold ideal at h
    unfold birth debit
    linarith
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min ((one_lt_div hb).mpr hv) ((one_lt_div ha).mpr he))
  have hx0 := one_pos.trans hx
  refine ⟨_,bid_positive hb hu hq (hb.trans hv) hx0,?_,fun M =>
    (stock_test hb hu hq hv hx.le (hx'.trans_le (min_le_left _ _)).le M).le⟩
  apply sub_pos.mp
  rw [bid_gap _ _ _ _ hx0.ne']
  exact div_pos (mul_pos (sub_pos.mpr (by rw [mul_comm]
                                          exact (lt_div_iff₀ ha).mp (hx'.trans_le
                                            (min_le_right _ _)))) (sub_pos.mpr hx)) hx0

end RenewableSelfRevision.Supply
