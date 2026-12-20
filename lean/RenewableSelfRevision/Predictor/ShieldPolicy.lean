import RenewableSelfRevision.Predictor.ShieldGate

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory

variable (P : Plan)

def Plan.radius := fixedRadius P.η 1 P.n
def Plan.window := fixedRadius P.η P.n P.n

def Plan.decision (x y z : Bits P.n) :=
  signal (frequency x) (frequency y) P.radius P.window ∧
    certify P.d P.t (frequency z) P.radius

def Plan.branch (k : ℝ) (x y z : Bits P.n) :=
  if P.decision x y z then waitInstall k P.d else plain k

def Plan.tree (k : ℝ) :=
  expectation (coins P.n (coupon P.t lowRate)) fun x =>
    expectation (coins P.n (coupon P.t k)) fun y =>
      expectation (coins P.n (coupon P.t k)) fun z => P.branch k x y z

theorem Plan.branch_range {k : ℝ} (hk : 0 ≤ k) (x y z : Bits P.n) :
    P.branch k x y z ∈ Icc (0:ℝ) 1 := by
  rw [Plan.branch]
  split
  · have hh := (wait_value hk P.hd.1.le).1
    exact ⟨hh.1,hh.2.trans (install_range hk).2⟩
  exact plain_range hk

theorem Plan.tree_range {k : ℝ} (hk : 0 < k) : P.tree k ∈ Icc (0:ℝ) 1 := by
  have hh := coins_law P.n (Ioo_subset_Icc_self (coupon_range P.ht.1 hk))
  have hl := coins_law P.n (Ioo_subset_Icc_self (coupon_range P.ht.1
    (show 0 < lowRate by norm_num [lowRate])))
  exact expectation_bounds hl fun _ => expectation_bounds hh fun _ =>
    expectation_bounds hh (P.branch_range hk.le _ _)

theorem Plan.tree_floor {k B : ℝ} (hk : 0 < k) (hb : B ≤ 1)
    (h : ∀ x y z, |frequency x-coupon P.t lowRate| ≤ P.radius →
      |frequency y-coupon P.t k| ≤ P.window →
      |frequency z-coupon P.t k| ≤ P.radius → B ≤ P.branch k x y z) :
    B - P.η - P.η - P.η ≤ P.tree k := by
  have hh := Ioo_subset_Icc_self (coupon_range P.ht.1 hk)
  have hc := coins_law P.n hh
  have hl := Ioo_subset_Icc_self (coupon_range P.ht.1 (show 0 < lowRate by norm_num [lowRate]))
  have he := P.he.1
  have hn : 1 ≤ (P.n:ℝ) := by exact_mod_cast P.hn
  refine fixed_coins_floor hl P.hn (by linarith) P.he le_rfl (fun x =>
    (expectation_bounds hc fun y => expectation_bounds hc (P.branch_range hk.le x y)).1) ?_
  intro x hx
  refine fixed_coins_floor hh P.hn (by linarith) P.he hn (fun y =>
    (expectation_bounds hc (P.branch_range hk.le x y)).1) ?_
  intro y hy
  exact fixed_coins_floor hh P.hn hb P.he le_rfl
    (fun z => (P.branch_range hk.le x y z).1) (fun z hz => h _ _ _ hx hy hz)

theorem Plan.low_floor : plain lowRate - P.η - P.η - P.η ≤ P.tree lowRate := by
  have hk : 0 < lowRate := by norm_num [lowRate]
  refine P.tree_floor hk (plain_range hk.le).2 ?_
  intro x y z hx hy _
  have hh := quiet (Ioo_subset_Icc_self (coupon_range P.ht.1 hk)) hx hy
  exact le_of_eq (if_neg (show ¬P.decision x y z from fun hd => hh hd.1)).symm

theorem Plan.high_floor :
    install highRate - highRate*P.d - P.η - P.η - P.η ≤ P.tree highRate := by
  have hk : 0 < highRate := by norm_num [highRate]
  refine P.tree_floor hk ((sub_le_self _ (mul_nonneg hk.le P.hd.1.le)).trans
    (install_range hk.le).2) ?_
  intro x y z hx hy hz
  have hd : P.decision x y z :=
    ⟨loud hx hy (P.sep.trans_le (le_abs_self _)),
      high_calibrated P.ht.1 ⟨P.hd.1.le,P.hd.2⟩ P.pass hz⟩
  rw [Plan.branch,if_pos hd]
  exact (wait_value hk.le P.hd.1.le).2

def Plan.policy (p : ℝ) := mix p (P.tree lowRate) (P.tree highRate)

theorem Plan.policy_bounds {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    informed p - (3*P.η+highRate*P.d) ≤ P.policy p ∧ P.policy p ≤ 1 := by
  have hl := P.tree_range (show 0 < lowRate by norm_num [lowRate])
  have hh := P.tree_range (show 0 < highRate by norm_num [highRate])
  have h0 := sub_nonneg.mpr hp.2
  rw [Plan.policy,informed,mix,mix]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left P.low_floor h0,
    mul_le_mul_of_nonneg_left P.high_floor hp.1,
    mul_le_of_le_one_left (mul_nonneg (by norm_num [highRate] : 0 ≤ highRate) P.hd.1.le) hp.2],
    by linarith [mul_le_of_le_one_right h0 hl.2,mul_le_of_le_one_right hp.1 hh.2]⟩

def Plan.slice (M : ℕ) := (P.d - 2*P.t)/M

def Plan.throughput (M : ℕ) (r : ℝ) := repair r 0 (P.slice M) ^ M

theorem Plan.slice_length {M : ℕ} (hm : 0 < M) :
    0 < P.slice M ∧ (M:ℝ)*P.slice M+2*P.t=P.d := by
  rw [Plan.slice]
  exact ⟨div_pos (by linarith [P.ht.2,P.hd.1]) (by positivity),
    by rw [mul_div_cancel₀ _ (by positivity)];ring⟩

theorem Plan.fast {M : ℕ} (hm : 0 < M) :
    Tendsto (P.throughput M) atTop (𝓝 1) := by
  simpa only [one_pow] using (repair_large le_rfl (P.slice_length hm).1).pow M

def Plan.paid (M : ℕ) (r p : ℝ) := P.throughput M r * P.policy p

theorem Plan.paid_floor {p r ε : ℝ} {M : ℕ} (hp : p ∈ Icc (0:ℝ) 1) (hm : 0 < M)
    (hr : 0 < r) (he : 1-ε ≤ P.throughput M r) :
    informed p - (3*P.η+highRate*P.d+ε) ≤ P.paid M r p := by
  have hh := repair_range hr le_rfl (P.slice_length hm).1
  have hv : P.throughput M r ≤ 1 := pow_le_one₀ hh.1.le hh.2.le
  obtain ⟨hl,hu⟩ := P.policy_bounds hp
  rw [Plan.paid]
  nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr hv) hu]

theorem finite_advantage {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ P : Plan, ∀ M : ℕ, 0 < M → ∀ᶠ r : ℝ in atTop,
      0 < r ∧ passive p < P.paid M r p ∧
        informed p-(3*P.η+P.η+2*highRate*P.d) ≤ P.paid M r p := by
  let δ := min (1/4) ((informed p-passive p)/8)
  have he : δ ∈ Ioc (0:ℝ) (1/4) :=
    ⟨lt_min (by norm_num) (div_pos (premium hp).2 (by norm_num)),min_le_left ..⟩
  have hs : δ ≤ (informed p-passive p)/8 := min_le_right ..
  obtain ⟨P,hd,_,hη⟩ := finite_plan (t:=δ/4) ⟨by linarith [he.1],by linarith [he.1]⟩
    he (show δ ∈ Ioc (0:ℝ) 1 from ⟨he.1,by linarith [he.2]⟩)
  refine ⟨P,fun M hm => ?_⟩
  filter_upwards [eventually_gt_atTop 0,(P.fast hm).eventually
    (lt_mem_nhds (show 1-δ < 1 by linarith [he.1]))] with r hr h
  have hl := P.paid_floor (Ioo_subset_Icc_self hp) hm hr h.le
  refine ⟨hr,?_⟩
  rw [hd,hη,highRate] at hl ⊢
  constructor <;> linarith [he.1]

theorem pre_baseline {p r : ℝ} {M n : ℕ} (hp : passive p < P.paid M r p)
    {t k H : ℝ} (ht : 0 < t) (hk : 0 < k) (fallback : ℝ) :
    fallback + repair k 0 t ^ n * exp (-lowRate*H) * passive p <
      fallback + repair k 0 t ^ n * exp (-lowRate*H) * P.paid M r p :=
  add_lt_add_left (mul_lt_mul_of_pos_left hp (mul_pos
    (pow_pos (repair_range hk le_rfl ht).1 n) (exp_pos _))) _

theorem work_margin {W d D : ℝ} (hd : d ≤ D) (hw : 10*D < W) (hD : 0 ≤ D) :
    0.85 < (W-d)/W := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem paid_store (D : ℝ) : ∃ W > (0:ℝ), 10*D < W :=
  ⟨10*|D|+1,by positivity,by linarith [le_abs_self D]⟩

end RenewableSelfRevision.Predictor

