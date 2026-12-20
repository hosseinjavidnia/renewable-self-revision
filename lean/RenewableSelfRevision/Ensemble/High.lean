import RenewableSelfRevision.Ensemble.Uniform

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Ensemble

theorem weighted_rows {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
    (nn : NN K) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, (K *ᵥ 1) i ≤ r) (n : ℕ) (i : S) :
    ((K^n) *ᵥ 1) i ≤ r^n := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,pow_succ]
    have he := monotone_vec nn (show ((K^n) *ᵥ 1) ≤ r^n • (1:S → ℝ)
      from fun j => by simpa using ih j) i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left (h _) (pow_nonneg hr n))

theorem count16 (n : ℕ) : 1 ≤ (1.045:ℝ)^n*(1/2)^(n/16) := by
  have ht := one_le_pow₀ (show (1:ℝ) ≤ 1.045^16*(1/2) by norm_num) (n:=n/16)
  rw [mul_pow,←pow_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le _ _)) (by positivity))

namespace Machine
variable {S : Type*} [Fintype S] [DecidableEq S] {b u q l D : ℝ} (M : Machine S b u q l D)

theorem row_ceiling {R : ℝ} (hb : b ≤ R) (hd : D-u*q*l/4 ≤ R)
    (x : Bool × S) : (slotPrice M.K M.J b u q (1/2) *ᵥ 1) x ≤ R := by
  have ht : (slotPrice M.K M.J b u q (1/2) *ᵥ 1) x =
      (slots M.K b u q *ᵥ 1) x -
        if x.1 then (1-1/2)*u*q*(M.J *ᵥ 1) x.2 else 0 := by
    rcases x with ⟨i,j⟩
    cases i <;> simp [mulVec,dotProduct,Fintype.sum_prod_type,slotPrice,sum_sub_distrib,mul_sum]
  rcases x with ⟨i,j⟩
  rw [ht,slots_mul]
  cases i
  · simp
    linarith
  have he := mul_le_mul_of_nonneg_left (M.row j).2 M.hu.1.le
  have hh := mul_le_mul_of_nonneg_left (M.turns j) (mul_nonneg M.hu.1.le M.hq.1.le)
  have hl := mul_le_mul_of_nonneg_left
    (M.hl.le.trans (M.rates.1.trans M.rates.2)) (sub_nonneg.mpr M.hu.2.le)
  simp only [Pi.one_apply,if_true]
  change _ + u*q*(M.K *ᵥ 1) j + u*(1-q)*(M.K *ᵥ 1) j - _ ≤ _
  linarith

theorem high {R : ℝ} (hb : b ≤ R) (hd : D-u*q*l/4 ≤ R) (n : ℕ) :
    q*M.returns n - (∑ i, M.ν i)*(1.045*R)^n ≤ M.enough n (n/16) := by
  have h := Marks.weighted M.trial M.nn M.hb M.hu M.hq (z:=1/2) (by norm_num)
    M.ordinary (M.priced _) M.commissioned (n:=n) (by positivity) (count16 n)
  have he := weighted_rows (slotPrice_nn M.nn M.marked M.sub M.hb.le
    (Ioo_subset_Icc_self M.hu) (Ioo_subset_Icc_self M.hq) (by norm_num))
      (M.hb.le.trans hb) (M.row_ceiling hb hd) n
  apply le_trans _ h.2.1
  apply sub_le_sub le_rfl
  apply h.1.trans
  rw [mul_pow,mul_left_comm (∑ _, _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [one_div] at he
  simp [survival,dotProduct,Fintype.sum_prod_type,atFull,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he _) (M.init _)

end Machine

theorem volume_mark {b u q l D R : ℝ} (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hl : b < l) (hD : b < D)
    (hb' : b ≤ R) (hd : D-u*q*l/4 ≤ R) (hR : 1.045*R < u*q*l) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop,
      ∀ {S : Type} [Fintype S] [DecidableEq S] (M : Machine S b u q l D),
      c*(∑ i, M.ν i)*one_factor b u l q^n ≤ M.enough n (n/16) := by
  obtain ⟨c,_,hc,_,h⟩ := uniform hb hu hq hl hD
  have he := half_pos (mul_pos hq.1 hc)
  have hp := hb.trans_le hb'
  refine ⟨_,he,?_⟩
  filter_upwards [suppress (K:=1) (by positivity : 0 ≤ 1.045*R)
    (hR.trans_le (single_floor hb hu hl hq)) he] with n hn
  intro S _ _ M
  have hs : 0 ≤ ∑ i, M.ν i := sum_nonneg fun i _ => M.init i
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left (h M n).1 hq.1.le,
      mul_le_mul_of_nonneg_left hn.le hs]) (M.high hb' hd n)

theorem numerical_high {b u q l : ℝ} (i : Plant)
    (hu : 0.995 ≤ u) (hq : 0.995 ≤ q) (hb : b ≤ 0.501)
    (hl : (match i with | .catalyst => 0.787 | .exchange => 0.907) ≤ l) :
    b ≤ 0.73 ∧ i.upper-u*q*l/4 ≤ 0.73 ∧
    1.045*0.73 < u*q*l ∧ 1.045*((0.507+i.upper)/2) < u*q*l := by
  have hp : (0.995:ℝ)*0.995 ≤ u*q := by gcongr
  have he := mul_le_mul_of_nonneg_left hl (show 0 ≤ u*q by
    exact (by norm_num : (0:ℝ) ≤ 0.995*0.995).trans hp)
  cases i <;> norm_num [Plant.upper] at he ⊢ <;> constructor
  all_goals first | linarith | (constructor <;> first | linarith | (constructor <;> linarith))

end RenewableSelfRevision.Ensemble
