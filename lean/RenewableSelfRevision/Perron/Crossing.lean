import RenewableSelfRevision.Perron.Factor
import RenewableSelfRevision.Markov.OrderedUse

/-! Finite-horizon first passage and the stopped exponential tilt. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law
open scoped Topology Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) (Y : S → A → ℝ)

def crossing (i : S) (B : ℝ) (w : List A) : Prop :=
  ∃ k ≤ w.length, B < Q.partialSum Y i w k

def hit (i : S) (B : ℝ) (n : ℕ) := Q.probability n i (crossing Q Y i B)

theorem crossing_end (i : S) (B : ℝ) (w : List A) (h : B < Q.accumulated Y i w) :
    crossing Q Y i B w := by
  refine ⟨w.length,le_rfl,?_⟩
  simpa only [partialSum,List.take_length] using h

theorem crossing_cons {B : ℝ} (hb : 0 ≤ B) (i : S) (a : A) (w : List A) :
    crossing Q Y i B (a::w) ↔ crossing Q Y (Q.dest i a) (B-Y i a) w := by
  constructor
  · rintro ⟨(_|k),hk,h⟩
    · simp [partialSum,accumulated,not_lt.mpr hb] at h
    · refine ⟨k,Nat.le_of_succ_le_succ hk,?_⟩
      simp only [partialSum,List.take_succ_cons,accumulated] at h
      unfold partialSum
      linarith
  · rintro ⟨k,hk,h⟩
    refine ⟨k+1,Nat.succ_le_succ hk,?_⟩
    simp only [partialSum,List.take_succ_cons,accumulated]
    unfold partialSum at h
    linarith

theorem hit_above {B : ℝ} (hb : B < 0) (i : S) (n : ℕ) : hit Q Y i B n = 1 := by
  have hh (w : List A) : crossing Q Y i B w := ⟨0,Nat.zero_le _, by
    simpa [partialSum,accumulated] using hb⟩
  simp [hit,probability,hh,Law.expect_const]

theorem hit_zero {B : ℝ} (hb : 0 ≤ B) (i : S) : hit Q Y i B 0 = 0 := by
  simp [hit,probability,expect_zero,crossing,partialSum,accumulated,not_lt.mpr hb]

theorem hit_succ {B : ℝ} (hb : 0 ≤ B) (i : S) (n : ℕ) :
    hit Q Y i B (n+1) = ∑ a, Q.p i a * hit Q Y (Q.dest i a) (B-Y i a) n := by
  simp only [hit,probability,expect_succ,smul_eq_mul,crossing_cons Q Y hb]

theorem probability_le_one (n : ℕ) (i : S) (F : List A → Prop) : Q.probability n i F ≤ 1 := by
  refine (Q.expect_mono ?_).trans (Q.expect_const n i (1:ℝ)).le
  intro w _
  split <;> norm_num

theorem probability_nonneg (n : ℕ) (i : S) (F : List A → Prop) : 0 ≤ Q.probability n i F := by
  refine (Q.expect_const n i (0:ℝ)).symm.le.trans (Q.expect_mono ?_)
  intro w _
  split <;> norm_num

theorem probability_sum (n : ℕ) (i : S) (F : List A → Prop) :
    Q.probability n i F =
    ∑ w ∈ (histories A n).filter F, Q.weightPath i w := by
  rw [sum_filter]
  simp [probability,Law.expect]

theorem probability_compl (n : ℕ) (i : S) (F : List A → Prop) :
    Q.probability n i (fun w => ¬ F w) = 1 - Q.probability n i F := by
  apply eq_sub_of_add_eq
  unfold probability
  rw [← expect_add]
  refine Eq.trans (Q.expect_congr ?_) (Q.expect_const n i (1 : ℝ))
  intro w _ _
  by_cases h : F w <;> simp [h]

open Block
variable [Fintype S] [Nonempty S]

abbrev shifted (a : ℝ) := (ofLaw Q).tilt Y a

theorem shifted_row {t : ℝ} (hz : (shifted Q Y t).eigen.root = 1)
    (i : S) (a : A) :
    (shifted Q Y t).eigen.v i * (shifted Q Y t).eigen.law.p i a =
    Q.p i a * exp (t * Y i a) * (shifted Q Y t).eigen.v (Q.dest i a) := by
  let e := (shifted Q Y t).eigen
  change e.v i * e.q i a = _
  rw [Eigen.q,hz,one_mul,mul_div_cancel₀ _ (e.positive i).ne']
  rfl

def transfer (t : ℝ) (i : S) (B : ℝ) (n : ℕ) :=
  (shifted Q Y t).eigen.v i * exp (-t*B) * hit (shifted Q Y t).eigen.law Y i B n

theorem transfer_succ {t : ℝ} (hz : (shifted Q Y t).eigen.root = 1)
    {B : ℝ} (hb : 0 ≤ B) (i : S) (n : ℕ) :
    transfer Q Y t i B (n+1) =
      ∑ a, Q.p i a * transfer Q Y t (Q.dest i a) (B-Y i a) n := by
  let e := (shifted Q Y t).eigen
  rw [transfer,hit_succ _ _ hb,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := shifted_row Q Y hz i a
  change e.v i * _ * (e.law.p i a * hit e.law Y (Q.dest i a) _ n) = _
  rw [mul_right_comm _ (exp _), ← mul_assoc (e.v i) (e.law.p i a),h,transfer]
  rw [show -t*(B-Y i a) = t*Y i a + -t*B by ring, exp_add]
  ring

/-- At first passage B−U lies in [−K,0). At all earlier times both sides
obey precisely the same linear recursion, even for periodic laws. -/
theorem stopped_comparison {t K c d : ℝ} (ht : 0 < t)
    (hz : (shifted Q Y t).eigen.root = 1) (hk : ∀ i a, Y i a ≤ K)
    (hc : ∀ i, c * (shifted Q Y t).eigen.v i * exp (t*K) ≤ 1) (hc0 : 0 ≤ c)
    (hd : ∀ i, 1 ≤ d * (shifted Q Y t).eigen.v i)
    (n : ℕ) (i : S) {B : ℝ} (hB : -K ≤ B) :
    c * transfer Q Y t i B n ≤ hit Q Y i B n ∧
    hit Q Y i B n ≤ d * transfer Q Y t i B n := by
  induction n generalizing i B
  all_goals
      rcases lt_or_ge B 0 with hb|hb
      · rw [hit_above Q Y hb, transfer, hit_above _ _ hb,mul_one,← mul_assoc,← mul_assoc]
        have he : exp (-t * B) ≤ exp (t*K) := exp_le_exp.mpr (by nlinarith)
        have hv : 1 ≤ exp (-t * B) := one_le_exp_iff.mpr (by nlinarith)
        exact ⟨(mul_le_mul_of_nonneg_left he
            (mul_nonneg hc0 ((shifted Q Y t).eigen.positive i).le)).trans (hc i),
          one_le_mul_of_one_le_of_one_le (hd i) hv⟩
  · simp [transfer,hit_zero _ _ hb]
  case succ.inr n ih =>
      rw [hit_succ Q Y hb,transfer_succ Q Y hz hb,mul_sum,mul_sum]
      constructor
      · refine sum_le_sum fun a _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih _ (by linarith [hk i a])).1 (Q.nn i a)
      · refine sum_le_sum fun a _ => ?_
        rw [mul_left_comm d]
        exact mul_le_mul_of_nonneg_left (ih _ (by linarith [hk i a])).2 (Q.nn i a)

theorem stopped_bounds {t K : ℝ} (ht : 0 < t)
    (hz : (shifted Q Y t).eigen.root = 1) (hk : ∀ i a, Y i a ≤ K)
    (n : ℕ) (i : S) {B : ℝ} (hB : -K ≤ B) :
    exp (-t*B) * hit (shifted Q Y t).eigen.law Y i B n ≤
      (shifted Q Y t).distortion * exp (t*K) * hit Q Y i B n ∧
    hit Q Y i B n ≤ (shifted Q Y t).distortion * exp (-t*B) := by
  let R := shifted Q Y t
  let e := R.eigen
  let D := R.distortion
  have hd : 0 < D := zero_lt_one.trans_le R.distortion_ge
  have hi := e.positive i
  have hK := exp_pos (t*K)
  let c := (D * exp (t*K) * e.v i)⁻¹
  let d := D / e.v i
  have hc (j : S) : c * e.v j * exp (t*K) ≤ 1 := by
    have hh : e.v j ≤ D * e.v i := (div_le_iff₀ hi).mp (R.distortion_bound j i)
    unfold c
    rw [mul_assoc,inv_mul_le_iff₀ (by positivity),mul_one,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh hK.le
  have hu (j : S) : 1 ≤ d * e.v j := by
    have hh : e.v i ≤ D * e.v j := (div_le_iff₀ (e.positive j)).mp (R.distortion_bound i j)
    unfold d
    rw [div_mul_eq_mul_div, le_div_iff₀ hi,one_mul]
    exact hh
  have hcp : 0 ≤ c := by unfold c; positivity
  obtain ⟨hl,hh⟩ := stopped_comparison Q Y ht hz hk hc hcp hu n i hB
  constructor
  · rw [transfer] at hl
    unfold c at hl
    rw [inv_mul_le_iff₀ (by positivity),mul_assoc,mul_comm (D * exp _) (e.v i),mul_assoc (e.v i)] at hl
    exact (mul_le_mul_iff_right₀ hi).mp hl
  · refine hh.trans ?_
    unfold d transfer
    rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hi.ne']
    exact mul_le_of_le_one_right (mul_nonneg hd.le (exp_pos _).le) (probability_le_one _ _ _ _)

end RenewableSelfRevision.Perron
