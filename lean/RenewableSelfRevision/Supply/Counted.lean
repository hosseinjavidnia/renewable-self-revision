import RenewableSelfRevision.Supply.Powered

/-! No change in polynomial order when a paid opportunity is missed.
The error is uniform over stock size and initial stock. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {b u q v r : ℝ} {M h n k m j : ℕ} {L : ℕ → ℝ}

theorem few_uses (hb : 0 < b) (hv : 0 < v) (hr : b < r)
    (hm : v/b ≤ (r/b)^m) (hj : j ≤ n) (hl : m*j ≤ n) :
    b^(n-j)*v^j ≤ r^n := by
  have hh : 1 < r/b := (one_lt_div hb).mpr hr
  have ht := (pow_le_pow_left₀ (div_pos hv hb).le hm j).trans
    (by rw [←pow_mul]; exact pow_le_pow_right₀ hh.le hl : ((r/b)^m)^j ≤ (r/b)^n)
  rw [div_pow,div_pow] at ht
  have hh' := (div_le_div_iff₀ (pow_pos hb j) (pow_pos hb n)).mp ht
  rw [show b^n=b^(n-j)*b^j by rw [←pow_add,Nat.sub_add_cancel hj],←mul_assoc] at hh'
  rw [mul_comm (v^j)] at hh'
  exact le_of_mul_le_mul_right hh' (pow_pos hb _)

theorem powerBounds.pos (hL : powerBounds L v k) (hv : 0 < v) (n : ℕ) :
    0 < L n := by
  obtain ⟨c,C,hc,_,hu⟩ := hL
  exact lt_of_lt_of_le (by positivity) (hu n).1

theorem served_pos (hb : 0 < b) (hu : 0 ≤ u) (hu' : u ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hl : ∀ i, 0 < L i) (M h n : ℕ) : 0 < served b u q L M h n := by
  obtain ⟨c,hc,htest⟩ := finite_ratio (fun _ : Fin (n+1) => 1)
    (fun j => mul_pos (pow_pos hb (n-j.val)) (hl j.val))
  refine lt_of_lt_of_le (one_div_pos.mpr hc) ?_
  rw [served,←avg_const u q n (1/c)]
  apply avg_mono hu hu' hq hq'
  intro w hw
  have ht := (uses_le (M:=M) h w).trans ((offers_le _).trans hw.le)
  exact (div_le_iff₀' hc).mpr (htest ⟨_,Nat.lt_succ_of_le ht⟩)

theorem served_comparison (hb : 0 < b) (hu : u ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 < v) (hr : b < r) (hL : powerBounds L v k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M h n : ℕ,
    c * (1+(n:ℝ))^k * (scalar b u q v M h n - r^n) ≤ served b u q L M h n ∧
    served b u q L M h n ≤ C * (1+(n:ℝ))^k * scalar b u q v M h n := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (v/b) ((one_lt_div hb).mpr hr)
  have hl := hL.pos hv
  obtain ⟨c,C,hc,hC,h⟩ := hL
  let a := c/(1+(m:ℝ))^k
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,C,ha,hC,fun M i n => ?_⟩
  unfold scalar served
  constructor
  · rw [mul_sub,sub_le_iff_le_add,←avg_const u q n (a*(1+(n:ℝ))^k*r^n),←avg_mul,←avg_add]
    apply avg_mono hu.1 hu.2 hq.1 hq.2
    intro w hw
    let j := uses M i w
    have hj : j ≤ n := (uses_le (M:=M) i w).trans ((offers_le _).trans hw.le)
    rcases le_or_gt (m*j) n with hh|hh
    · exact (mul_le_mul_of_nonneg_left (few_uses hb hv hr hm.le hj hh)
        (by positivity : 0 ≤ a * (1+(n:ℝ))^k)).trans
        (le_add_of_nonneg_left (mul_pos (pow_pos hb _) (hl _)).le)
    have h' : (n:ℝ) < (m:ℝ)*j := by exact_mod_cast hh
    have hu' : a * (1+(n:ℝ))^k ≤ c * (1+(j:ℝ))^k := by
      unfold a
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,←mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) k) hc.le
    refine le_trans ?_ (le_add_of_nonneg_right (by have := hb.trans hr; positivity))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hu' (pow_pos hv j).le).trans (h j).1) (pow_pos hb _).le
  · rw [←avg_mul]
    apply avg_mono hu.1 hu.2 hq.1 hq.2
    intro w hw
    let j := uses M i w
    have hj : j ≤ n := (uses_le (M:=M) i w).trans ((offers_le _).trans hw.le)
    rw [mul_left_comm (C * _)]
    refine mul_le_mul_of_nonneg_left ((h j).2.trans ?_) (pow_pos hb _).le
    gcongr

end RenewableSelfRevision.Supply
