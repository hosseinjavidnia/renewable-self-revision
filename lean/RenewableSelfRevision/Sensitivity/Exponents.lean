import RenewableSelfRevision.Sensitivity.Window

/-! Extended-real log rates for arbitrary nonnegative mass sequences. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Filter Finset Perron Perron.Block Real
open scoped Topology Classical
variable {u : ℕ → ℝ} {a : ℝ}

def timeRate (v : ℕ → ℝ) : EReal := limsup (fun n => Upper.rateOf n (v n)) atTop

theorem upper_time {v : ℕ → ℝ} (h : ∀ᶠ n in atTop, v n ≤ exp (n*a)) :
    timeRate v ≤ (a:EReal) := by
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h,eventually_gt_atTop 0] with n hh hn
  exact (Upper.rateOf_mono n hh).trans_eq (Upper.rateOf_exp hn a)

theorem crossing_rate {n : ℕ} (hn : 0 < n) (hu : 0 ≤ u n) :
    u n ^ (1 / (n:ℝ)) ≤ exp a ↔ u n ≤ exp (n*a) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hu (1/n)) (exp_pos a).le hp,
    ← Real.rpow_mul hu,one_div,inv_mul_cancel₀ hp.ne',rpow_one,Real.rpow_natCast,exp_nat_mul]

theorem lower_time {v : ℕ → ℝ} (h : ∃ᶠ n : ℕ in atTop, exp (n*a) ≤ v n) :
    (a:EReal) ≤ timeRate v := by
  refine le_limsup_of_frequently_le ?_
  refine (h.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_
  exact (Upper.rateOf_exp hn.2 a).symm.trans_le (Upper.rateOf_mono n hn.1)

theorem frequent_mass (hu : ∀ n, 0 ≤ u n) (h : exp a < factor u) :
    ∃ᶠ n : ℕ in atTop, exp (n*a) < u n := by
  have hl := isCoboundedUnder_le_of_eventually_le (f := fun n : ℕ => u n ^ (1/(n:ℝ))) atTop
    (Eventually.of_forall fun n => Real.rpow_nonneg (hu n) _)
  have he := frequently_lt_of_lt_limsup hl h
  exact (he.and_eventually (eventually_gt_atTop 0)).mono fun n hn =>
    lt_of_not_ge fun h' => hn.1.not_ge ((crossing_rate hn.2 (hu n)).mpr h')

theorem small_tail {b C : ℝ} (h : a < b) :
    ∀ᶠ n : ℕ in atTop, C * exp (n*a) ≤ exp (n*b) := by
  have ht := ((Perron.exp_decay (sub_pos.mpr h) 0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C * exp (-(b-a)*n+0) < 1 at hn
  rw [show -(b-a)*n+0 = n*a-n*b by ring,exp_sub,←mul_div_assoc,
    div_lt_iff₀ (exp_pos _),one_mul] at hn
  exact hn.le

theorem subtract_tail {v : ℕ → ℝ} {a b d c C : ℝ}
    (hu : ∀ n, 0 ≤ u n) (h : exp b < factor u) (hd : d < b) (ha : a+c < b)
    (hh : ∀ n : ℕ, u n ≤ exp (n*c) * v n + C * exp (n*d)) :
    (a:EReal) ≤ timeRate v := by
  apply lower_time
  have h1 := small_tail (C := 2*C) hd
  have h2 := small_tail (C := 2) ha
  refine ((frequent_mass hu h).and_eventually (h1.and h2)).mono fun n hn => ?_
  apply (mul_le_mul_iff_right₀ (exp_pos (n*c))).mp
  rw [← exp_add,← mul_add, add_comm c a]
  linarith [hh n,hn.1,hn.2.1,hn.2.2]

variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (M : Block S A) (o : S)

theorem bounded_mass (F : List A → Prop) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => M.mass o F n ^ (1 / (n:ℝ))) := by
  refine (M.unrestricted_rate o).isBoundedUnder_le.mono_le ?_
  refine Eventually.of_forall fun n => Real.rpow_le_rpow (M.mass_nn o F n) ?_
    (div_nonneg zero_le_one (Nat.cast_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => M.weight_nn _ _)

theorem eventual_mass (F : List A → Prop) (h : factor (M.mass o F) < exp a) :
    ∀ᶠ n : ℕ in atTop, M.mass o F n ≤ exp (n*a) := by
  filter_upwards [eventually_lt_of_limsup_lt h (bounded_mass M o F),eventually_gt_atTop 0]
    with n hh hn
  exact (crossing_rate hn (M.mass_nn o F n)).mp hh.le

theorem maximum_mass (F : List A → Prop) : factor (M.mass o F) ≤ M.eigen.root := by
  have he := (M.unrestricted_rate o).limsup_eq
  have hi : (fun n : ℕ => M.mass o F n ^ (1/(n:ℝ))) ≤ᶠ[atTop]
      (fun n => (∑ w ∈ Markov.histories A n, M.weight o w) ^ (1/(n:ℝ))) := by
    refine Eventually.of_forall fun n => Real.rpow_le_rpow (M.mass_nn o F n) ?_
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => M.weight_nn _ _)
  have hl := isCoboundedUnder_le_of_eventually_le (f := fun n : ℕ => M.mass o F n ^ (1/(n:ℝ)))
    atTop (Eventually.of_forall fun n => Real.rpow_nonneg (M.mass_nn o F n) _)
  exact (limsup_le_limsup hi hl (M.unrestricted_rate o).isBoundedUnder_le).trans_eq he

end RenewableSelfRevision.Sensitivity
