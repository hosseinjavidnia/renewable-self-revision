import RenewableSelfRevision.Entry.Rates

/-! A fixed paid prefix is a special case of a clock asymptotic to n and
a multiplier with sublinear log. No uniformity in capacity is required. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Upper
open scoped Topology Classical

structure Clock (m : ℕ → ℕ) : Prop where
  cofinal : Tendsto m atTop atTop
  ratio : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 1)

structure Cost (a : ℕ → ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < a n
  negligible : Tendsto (fun n : ℕ => log (a n)/n) atTop (𝓝 0)

theorem Clock.delay (k : ℕ) : Clock (fun n => n-k) := by
  constructor
  · exact tendsto_atTop.2 fun b => (eventually_ge_atTop (b+k)).mono (fun n h => by omega)
  · have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (k:ℝ)
    have ht := hh.const_sub 1
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with n hn hp
    rw [Nat.cast_sub hn,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem Cost.constant {a : ℝ} (ha : 0 < a) : Cost (fun _ => a) :=
  ⟨Eventually.of_forall fun _ => ha,tendsto_natCast_atTop_atTop.const_div_atTop (log a)⟩

variable {m : ℕ → ℕ} {a : ℕ → ℝ} {x y : ℝ}

theorem Cost.mul_constant (h : Cost a) {d : ℝ} (hd : 0 < d) :
    Cost (fun n => a n * d) := by
  refine ⟨h.positive.mono (fun _ hn => mul_pos hn hd),?_⟩
  have he := h.negligible.add (Cost.constant hd).negligible
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [h.positive] with n hn
  rw [log_mul hn.ne' hd.ne',add_div]

theorem scale (hm : Clock m) (ha : Cost a) (x : ℝ) :
    Tendsto (fun n : ℕ => log (a n * exp (m n * x)) / n) atTop (𝓝 x) := by
  have h := ha.negligible.add (hm.ratio.mul_const x)
  rw [one_mul,zero_add] at h
  refine h.congr' ?_
  filter_upwards [ha.positive] with n hn
  rw [log_mul hn.ne' (exp_pos _).ne',log_exp,add_div,div_mul_eq_mul_div]

theorem upper_price (hm : Clock m) (ha : Cost a) (h : x < y) :
    ∀ᶠ n : ℕ in atTop, a n * exp (m n * x) ≤ exp (n*y) := by
  filter_upwards [(scale hm ha x).eventually_lt_const h,ha.positive,eventually_gt_atTop 0]
    with n hn hp hg
  rw [← log_le_log_iff (mul_pos hp (exp_pos _)) (exp_pos _),log_exp]
  exact ((div_lt_iff₀' (by positivity : (0:ℝ) < n)).mp hn).le

theorem lower_price (hm : Clock m) (ha : Cost a) (h : x < y) :
    ∀ᶠ n : ℕ in atTop, exp (n*x) ≤ a n * exp (m n * y) := by
  filter_upwards [(scale hm ha y).eventually_const_lt h,ha.positive,eventually_gt_atTop 0]
    with n hn hp hg
  rw [← log_le_log_iff (exp_pos _) (mul_pos hp (exp_pos _)),log_exp]
  exact ((lt_div_iff₀' (by positivity : (0:ℝ) < n)).mp hn).le

theorem widen : Tendsto (fun ε : ℝ => 2*ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).const_mul (2:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact mul_pos (by norm_num : (0:ℝ) < 2) (show 0 < ε from he)

theorem narrow : Tendsto (fun ε : ℝ => ε/2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).div_const (2:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact div_pos (show 0 < ε from he) (by norm_num : (0:ℝ) < 2)

end RenewableSelfRevision.Entry
