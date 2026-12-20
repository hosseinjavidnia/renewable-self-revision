import RenewableSelfRevision.Perron.Tilt

/-! Finite-horizon change of measure over arbitrary sets of histories. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Finset
variable {S A : Type*} [Fintype A]

def ofLaw (Q : Markov.Law S A) : Block S A where
  dest := Q.dest
  p := Q.p
  nn := Q.nn
  live := by
    intro i
    by_contra! h
    have := sum_nonpos (s := univ) (fun a _ => h a)
    rw [Q.total] at this
    norm_num at this
  reach := Q.reach

def unitEigen (Q : Markov.Law S A) : (ofLaw Q).Eigen where
  root := 1
  v := fun _ => 1
  row := by intro i; simp [op_apply,ofLaw,Q.total]
  pos := one_pos
  positive := fun _ => one_pos

theorem weight_ofLaw (Q : Markov.Law S A) (i : S) (w : List A) :
    (ofLaw Q).weight i w = Q.weightPath i w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => rw [weight,ih]; rfl

variable [Fintype S] [Nonempty S]

theorem root_ofLaw (Q : Markov.Law S A) : (ofLaw Q).eigen.root = 1 :=
  (ofLaw Q).eigen.root_unique (Classical.arbitrary S) (unitEigen Q)

theorem law_ofLaw (Q : Markov.Law S A) : (ofLaw Q).eigen.law = Q := by
  have hv : (ofLaw Q).slack (unitEigen Q).root (ofLaw Q).eigen.v = 0 := by
    apply sub_eq_zero.mpr
    rw [← (ofLaw Q).eigen.root_unique (Classical.arbitrary S) (unitEigen Q)]
    exact funext (ofLaw Q).eigen.row
  obtain ⟨c,hc⟩ := (unitEigen Q).scalar_of_eigen (Classical.arbitrary S) hv
  have h (i : S) : (ofLaw Q).eigen.v i = c := by rw [hc]; simp [unitEigen]
  have hp : (ofLaw Q).eigen.q = Q.p := by
    funext i a
    have hh := (ofLaw Q).eigen.positive i
    rw [h] at hh
    rw [Eigen.q,root_ofLaw,h,h,one_mul,mul_div_cancel_right₀ _ hh.ne']
    rfl
  change Markov.Law.mk Q.dest (ofLaw Q).eigen.q _ _ _ = Q
  congr

theorem pressure_ofLaw_zero (Q : Markov.Law S A) (Y : S → A → ℝ) :
    (ofLaw Q).pressure Y 0 = 0 := by
  rw [pressure_zero,root_ofLaw,Real.log_one]

theorem localMean_ofLaw (Q : Markov.Law S A) (Y : S → A → ℝ) (o : S) :
    (ofLaw Q).localMean Y o = Q.mean o (Q.row Y) := by
  rw [localMean,law_ofLaw]

variable (P : Block S A) (Y : S → A → ℝ)

theorem tilt_weight (t : ℝ) (i : S) (w : List A) :
    (P.tilt Y t).weight i w =
    P.weight i w * Real.exp (t * P.eigen.law.accumulated Y i w) := by
  induction w generalizing i with
  | nil => simp [weight,Markov.Law.accumulated]
  | cons a w ih =>
    rw [weight,weight,ih,Markov.Law.accumulated,mul_add,Real.exp_add]
    change P.p i a * Real.exp (t * Y i a) *
      (P.weight (P.dest i a) w * Real.exp (t * P.eigen.law.accumulated Y (P.dest i a) w)) =
      P.p i a * P.weight (P.dest i a) w *
        (Real.exp (t * Y i a) * Real.exp (t * P.eigen.law.accumulated Y (P.dest i a) w))
    ring

theorem tilt_last (t : ℝ) (i : S) (w : List A) :
    (P.tilt Y t).eigen.law.last i w = P.eigen.law.last i w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => exact ih (P.dest i a)

theorem tilt_identity (t : ℝ) (i : S) (w : List A) :
    P.weight i w * Real.exp (t * P.eigen.law.accumulated Y i w) =
      Real.exp (w.length * P.pressure Y t) *
        ((P.tilt Y t).eigen.v i / (P.tilt Y t).eigen.v (P.eigen.law.last i w)) *
        (P.tilt Y t).eigen.law.weightPath i w := by
  rw [← tilt_weight,(P.tilt Y t).eigen.telescoping,tilt_last,pressure,
      Real.exp_nat_mul,Real.exp_log (P.tilt Y t).eigen.pos,mul_div_assoc]

/-- A common, finite, deliberately non-optimal bound on endpoint ratios. -/
def distortion : ℝ := ∑ i, ∑ j, P.eigen.v i / P.eigen.v j

theorem distortion_bound (i j : S) : P.eigen.v i / P.eigen.v j ≤ P.distortion := by
  have hn (i j : S) := (div_pos (P.eigen.positive i) (P.eigen.positive j)).le
  exact (single_le_sum (fun k _ => hn i k) (mem_univ j)).trans
    (single_le_sum (fun k _ => sum_nonneg (fun l _ => hn k l)) (mem_univ i))

theorem distortion_ge : 1 ≤ P.distortion := by
  obtain ⟨i⟩ := ‹Nonempty S›
  simpa only [div_self (P.eigen.positive i).ne'] using P.distortion_bound i i

theorem event_upper (t b : ℝ) (i : S) (n : ℕ) (F : Finset (List A))
    (hF : ∀ w ∈ F, List.length w = n)
    (hb : ∀ w ∈ F, 0 < P.weight i w → b ≤ t * P.eigen.law.accumulated Y i w) :
    ∑ w ∈ F, P.weight i w ≤
      (P.tilt Y t).distortion * Real.exp (n * P.pressure Y t - b) := by
  let R := P.tilt Y t
  let c := R.distortion * Real.exp (n * P.pressure Y t - b)
  have hc : 0 ≤ c := mul_nonneg (zero_le_one.trans R.distortion_ge) (Real.exp_pos _).le
  have hf : F ⊆ Markov.histories A n := fun w hw => (Markov.mem_histories ..).mpr (hF w hw)
  have hh (w : List A) (hw : w ∈ F) : P.weight i w ≤ c * R.eigen.law.weightPath i w := by
    rcases le_or_gt (P.weight i w) 0 with hz|hp
    · exact hz.trans <| mul_nonneg hc (R.eigen.law.weightPath_nn i w)
    apply (mul_le_mul_iff_left₀ (Real.exp_pos b)).mp
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb w hw hp)) hp.le)
    rw [tilt_identity,hF w hw]
    have h : c * R.eigen.law.weightPath i w * Real.exp b =
        Real.exp (n * P.pressure Y t) * R.distortion * R.eigen.law.weightPath i w := by
      unfold c
      rw [Real.exp_sub]
      have := Real.exp_pos b
      field_simp
    rw [h]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (R.distortion_bound _ _) (Real.exp_pos _).le)
      (R.eigen.law.weightPath_nn i w)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have hw := (sum_le_sum_of_subset_of_nonneg hf (fun w _ _ => R.eigen.law.weightPath_nn i w)).trans_eq
    (R.eigen.law.totalPath n i)
  exact mul_le_of_le_one_right hc hw

theorem service_bound (s B : ℝ) (hs : 0 ≤ s) (i : S) (n : ℕ) (F : Finset (List A))
    (hF : ∀ w ∈ F, List.length w = n)
    (hB : ∀ w ∈ F, 0 < P.weight i w → P.eigen.law.accumulated Y i w ≤ B) :
    ∑ w ∈ F, P.weight i w ≤
      (P.tilt Y (-s)).distortion * Real.exp (s * B + n * P.pressure Y (-s)) := by
  rw [add_comm, ← sub_neg_eq_add, ← neg_mul]
  exact P.event_upper Y (-s) (-s*B) i n F hF fun w hw hp =>
    mul_le_mul_of_nonpos_left (hB w hw hp) (neg_nonpos.mpr hs)

theorem cycle_bound (t : ℝ) (i : S) (w : List A) (hw : 0 < P.weight i w)
    (hclosed : P.eigen.law.last i w = i) :
    Real.log (P.weight i w) + t * P.eigen.law.accumulated Y i w ≤
      w.length * P.pressure Y t := by
  let R := P.tilt Y t
  have hh := single_le_sum (fun v _ => R.eigen.law.weightPath_nn i v)
    ((Markov.mem_histories w.length w).mpr rfl)
  rw [R.eigen.law.totalPath] at hh
  rw [← Real.exp_le_exp,Real.exp_add,Real.exp_log hw,P.tilt_identity,hclosed,
    div_self (R.eigen.positive i).ne',mul_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hh

end RenewableSelfRevision.Perron.Block
