import RenewableSelfRevision.Predictor.ShieldPolicy
noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning Set Real Filter Topology
open scoped Classical
variable (P : Plan)

/-- Keep the paid pre-comparison baseline x fixed throughout. -/
def given (x : Bits P.n) (k : ℝ) :=
  expectation (coins P.n (coupon P.t k)) fun y =>
    expectation (coins P.n (coupon P.t k)) fun z => P.branch k x y z

def usual (x : Bits P.n) := |frequency x-coupon P.t lowRate| ≤ P.radius

theorem given_range (x : Bits P.n) {k : ℝ} (hk : 0 < k) : given P x k ∈ Icc (0:ℝ) 1 := by
  have hh := coins_law P.n (Ioo_subset_Icc_self (coupon_range P.ht.1 hk))
  exact expectation_bounds hh fun y => expectation_bounds hh (P.branch_range hk.le x y)

theorem given_floor (x : Bits P.n) {k B : ℝ} (hk : 0 < k) (hb : B ≤ 1)
    (h : ∀ y z, |frequency y-coupon P.t k| ≤ P.window →
      |frequency z-coupon P.t k| ≤ P.radius → B ≤ P.branch k x y z) :
    B - P.η - P.η ≤ given P x k := by
  have hh := Ioo_subset_Icc_self (coupon_range P.ht.1 hk)
  have hc := coins_law P.n hh
  have hn : 1 ≤ (P.n:ℝ) := by exact_mod_cast P.hn
  refine fixed_coins_floor hh P.hn (by linarith [P.he.1]) P.he hn (fun y =>
    (expectation_bounds hc (P.branch_range hk.le x y)).1) ?_
  intro y hy
  exact fixed_coins_floor hh P.hn hb P.he le_rfl
    (fun z => (P.branch_range hk.le x y z).1) (fun z hz => h _ _ hy hz)

variable {P} {x : Bits P.n} {p : ℝ}

theorem conditional_low (hx : usual P x) :
    plain lowRate - P.η - P.η ≤ given P x lowRate := by
  have hk : 0 < lowRate := by norm_num [lowRate]
  refine given_floor P x hk (plain_range hk.le).2 ?_
  intro y z hy _
  have hh := quiet (Ioo_subset_Icc_self (coupon_range P.ht.1 hk)) hx hy
  exact le_of_eq (if_neg (show ¬P.decision x y z from fun hd => hh hd.1)).symm

theorem conditional_high (hx : usual P x) :
    install highRate - highRate*P.d - P.η - P.η ≤ given P x highRate := by
  have hk : 0 < highRate := by norm_num [highRate]
  refine given_floor P x hk ((sub_le_self _ (mul_nonneg hk.le P.hd.1.le)).trans
    (install_range hk.le).2) ?_
  intro y z hy hz
  have hd : P.decision x y z :=
    ⟨loud hx hy (P.sep.trans_le (le_abs_self _)),
      high_calibrated P.ht.1 ⟨P.hd.1.le,P.hd.2⟩ P.pass hz⟩
  rw [Plan.branch,if_pos hd]
  exact (wait_value hk.le P.hd.1.le).2

def benchmark (P : Plan) (x : Bits P.n) (p : ℝ) :=
  mix p (given P x lowRate) (given P x highRate)

theorem benchmark_bound (hp : p ∈ Icc (0:ℝ) 1) (hx : usual P x) :
    informed p - (2*P.η+highRate*P.d) ≤ benchmark P x p ∧ benchmark P x p ≤ 1 := by
  have hl := given_range P x (show 0 < lowRate by norm_num [lowRate])
  have hh := given_range P x (show 0 < highRate by norm_num [highRate])
  have h0 := sub_nonneg.mpr hp.2
  rw [benchmark,informed,mix,mix]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (conditional_low hx) h0,
    mul_le_mul_of_nonneg_left (conditional_high hx) hp.1,
    mul_le_of_le_one_left (mul_nonneg (by norm_num [highRate] : 0 ≤ highRate) P.hd.1.le) hp.2],
    by linarith [mul_le_of_le_one_right h0 hl.2,mul_le_of_le_one_right hp.1 hh.2]⟩

theorem benchmark_nonneg (hp : p ∈ Icc (0:ℝ) 1) (x : Bits P.n) :
    0 ≤ benchmark P x p :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (given_range P x
    (show 0 < lowRate by norm_num [lowRate])).1)
      (mul_nonneg hp.1 (given_range P x (show 0 < highRate by norm_num [highRate])).1)

theorem informed_cap (hp : p ∈ Icc (0:ℝ) 1) : informed p ≤ 1 := by
  have hl := plain_range (show 0 ≤ lowRate by norm_num [lowRate])
  have hh := install_range (show 0 ≤ highRate by norm_num [highRate])
  rw [informed,mix]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hp.2) hl.2,
    mul_le_of_le_one_right hp.1 hh.2]

end RenewableSelfRevision.Admission
