import RenewableSelfRevision.Predictor.Coins
import RenewableSelfRevision.Predictor.Preparation

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

def slot (r h k b τ : ℝ) (x : Bool) :=
  repair r h 1 ^ 3 * exp (-(h*τ)) *
    (if x then repair k b τ else repair b k τ + noProbeYet k b τ * repair r h 1) *
    repair r h 1

def words (n : ℕ) (r h k b τ : ℝ) (x : Bits n) := ∏ i, slot r h k b τ (x i)

theorem slot_total (r h k b τ : ℝ) : ∑ x, slot r h k b τ x = register r h k b τ := by
  simp [slot,register]
  ring

theorem words_total (n : ℕ) (r h k b τ : ℝ) :
    ∑ x, words n r h k b τ x = register r h k b τ ^ n := by
  unfold words
  rw [←Fintype.prod_sum (fun _i : Fin n => slot r h k b τ)]
  simp only [slot_total,prod_const,card_univ,Fintype.card_fin]

variable {r h k K b τ : ℝ}

theorem slot_range (hr : 0 < r) (hh : 0 ≤ h) (hk : 0 < k) (hb : 0 < b) (ht : 0 < τ)
    (x : Bool) : slot r h k b τ x ∈ Icc 0 (weight (repair k b τ) x) := by
  have he := repair_range hr hh zero_lt_one
  have hu := (repair_range hk hb.le ht).1
  have hv := (repair_range hb hk.le ht).1
  have ha := he.1
  have hn : 0 < noProbeYet k b τ := exp_pos _
  have hs : 0 ≤ slot r h k b τ x := by
    unfold slot noProbeYet
    split <;> positivity
  have hm := mul_le_one₀ (pow_le_one₀ (n:=3) ha.le he.2.le) (exp_pos (-(h*τ))).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine ⟨hs,?_⟩
  rw [slot]
  refine (mul_le_of_le_one_right (by split <;> positivity)
    he.2.le).trans ?_
  refine (mul_le_of_le_one_left (by split <;> positivity) hm).trans ?_
  cases x with
  | true => exact le_rfl
  | false =>
    change repair b k τ + noProbeYet k b τ * repair r h 1 ≤ 1 - repair k b τ
    have hu := mul_le_of_le_one_right (show 0 ≤ noProbeYet k b τ from hn.le) he.2.le
    linarith [assay_partition hk hb τ]

theorem words_range (hr : 0 < r) (hh : 0 ≤ h) (hk : 0 < k) (hb : 0 < b) (ht : 0 < τ)
    {n : ℕ} (x : Bits n) : words n r h k b τ x ∈ Icc 0 (coins n (repair k b τ) x) := by
  have hs := slot_range hr hh hk hb ht
  exact ⟨prod_nonneg fun _ _ => (hs _).1,
    prod_le_prod (fun _ _ => (hs _).1) (fun _ _ => (hs _).2)⟩

def goodWeight (n : ℕ) (r h k K b τ : ℝ) :=
  ∑ x : Bits n, ∑ y : Bits n,
    if frequency x < frequency y then
      words n r h k b τ x * words n r h K b τ y * repair r h 1 else 0

def correctMass (n : ℕ) (p q : ℝ) :=
  expectation (coins n p) (fun x => expectation (coins n q)
    (fun y => if frequency x < frequency y then 1 else 0))

theorem correct_lower {n : ℕ} (hn : 0 < n) {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (hd : p < q) :
    1 - mistake n (q-p) ≤ correctMass n p q := by
  let d := (q-p)/2
  have hh : 0 ≤ d := by unfold d;linarith
  have he : 1 - mistake n (q-p) =
      1 - 2*exp (-(2*n*d^2)) - 2*exp (-(2*n*d^2)) := by
    rw [mistake,show 2*n*d^2=n*(q-p)^2/2 by unfold d;ring]
    ring
  rw [he]
  refine coins_floor hp hn (by linarith [exp_pos (-(2*n*d^2))]) hh (fun x =>
    (expectation_bounds (coins_law n hq) (fun y => by split <;> simp)).1) ?_
  intro x hx
  refine coins_floor hq hn le_rfl hh (by intro y;split <;> simp) ?_
  intro y hy
  split
  · exact le_rfl
  · rename_i h
    unfold d at hx hy
    linarith [(abs_lt.mp hx).2,(abs_lt.mp hy).1]



theorem good_weight {n : ℕ} (hn : 0 < n) (hr : 0 < r) (hh : 0 ≤ h)
    (hk : 0 < k) (hK : k < K) (hb : 0 < b) (ht : 0 < τ) :
    max 0 (prepared n r h k K b τ - mistake n (repair K b τ-repair k b τ)) ≤
      goodWeight n r h k K b τ := by
  let p := repair k b τ
  let q := repair K b τ
  have hp := Ioo_subset_Icc_self (repair_range hk hb.le ht)
  have hq := Ioo_subset_Icc_self (repair_range (hk.trans hK) hb.le ht)
  have hs := repair_range hr hh zero_lt_one
  have hv := words_range hr hh hk hb ht (n:=n)
  have hu := words_range hr hh (hk.trans hK) hb ht (n:=n)
  refine max_le ?_ ?_
  · refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    split
    · exact mul_nonneg (mul_nonneg (hv x).1 (hu y).1) hs.1.le
    exact le_rfl
  have he : prepared n r h k K b τ =
      ∑ x : Bits n, ∑ y : Bits n,
        words n r h k b τ x * words n r h K b τ y * repair r h 1 := by
    simp only [←sum_mul,←mul_sum,words_total,prepared,mul_pow]
  have hl : (1:ℝ) = ∑ x : Bits n, ∑ y : Bits n, coins n p x * coins n q y := by
    simp only [←mul_sum,p,q,(coins_law n hp).sum,(coins_law n hq).sum,mul_one]
  have hu' : prepared n r h k K b τ - goodWeight n r h k K b τ ≤ 1 - correctMass n p q := by
    conv_rhs => rw [hl]
    rw [he,goodWeight,correctMass,expectation,←sum_sub_distrib,←sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [expectation,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : frequency x < frequency y
    · simp [h]
    simp only [if_neg h,mul_zero,sub_zero]
    exact (mul_le_of_le_one_right (mul_nonneg (hv x).1 (hu y).1) hs.2.le).trans
      (mul_le_mul (hv x).2 (hu y).2 (hu y).1 ((hv x).1.trans (hv x).2))
  unfold p q at hu'
  linarith [correct_lower hn hp hq (repair_strict hk.le hb.le ht hK)]

theorem word_cost (n : ℕ) {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) :
    2*n*c ≤ 2*n*(5*c+w)+w := by
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hc,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hw]

end RenewableSelfRevision.Predictor

