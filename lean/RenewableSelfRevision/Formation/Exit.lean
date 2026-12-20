import RenewableSelfRevision.Formation.Counts

open Finset Filter Real Topology RenewableSelfRevision.Entry
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation

def tail (b : ℝ) (Z : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, Z i * b^(n-1-i)

theorem tail_step (b : ℝ) (Z : ℕ → ℝ) (n : ℕ) :
    tail b Z (n+1) = b * tail b Z n + Z n := by
  rw [tail,tail,sum_range_succ,mul_sum]
  simp only [Nat.succ_sub_one,Nat.sub_self,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show n-i = n-1-i+1 by omega, pow_succ]
  ring

/-- After a first exit, even a unit charge for the exit followed by the
full passive upper law is summable at the fitted active rate. -/
theorem first_exit {C b x : ℝ} (hc : 0 < C) (hb : 0 ≤ b) (hx : b < x)
    {Z : ℕ → ℝ} (h : ∀ i, Z i ≤ C*x^i) (n : ℕ) :
    tail b Z n ≤ C/(x-b)*x^n := by
  induction n with
  | zero =>
    simp [tail]
    exact div_nonneg hc.le (sub_nonneg.mpr hx.le)
  | succ n ih =>
    rw [tail_step]
    apply (add_le_add (mul_le_mul_of_nonneg_left ih hb) (h n)).trans
    rw [pow_succ]
    have hn := (sub_pos.mpr hx).ne'
    exact le_of_eq (by field_simp; ring)

theorem all_times {Y : ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, Y n ≤ exp (n*a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Y n ≤ C*exp a ^ n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  let c (i : ℕ) := |Y i| / exp (i*a)
  let C := 1 + ∑ i ∈ range m, c i
  have hc (i : ℕ) : 0 ≤ c i := by unfold c; positivity
  have hp : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun i _ => hc i)
  refine ⟨C,one_pos.trans_le hp,fun n => ?_⟩
  rw [← exp_nat_mul]
  rcases le_or_gt m n with hx|hx
  · exact (hm n hx).trans (le_mul_of_one_le_left (exp_pos _).le hp)
  have he : c n ≤ C := le_trans
    (single_le_sum (fun i _ => hc i) (mem_range.mpr hx))
    (le_add_of_nonneg_left zero_le_one)
  exact (le_abs_self _).trans ((div_le_iff₀ (exp_pos _)).mp he)

/-- If a qualified count is only possible while active, the lower
threshold on the whole history forces the same threshold on its active
prefix. One arbitrary extra mark is allowed at permanent loss. -/
theorem before_exit {r ε x y : ℝ} {j n : ℕ}
    (hj : j ≤ n) (hr : 2*ε ≤ r) (hn : 1 ≤ n*ε)
    (hy : y ≤ x+1) (h : n*(r-ε) ≤ y) :
    j*(r-2*ε) ≤ x := by
  have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ n by exact_mod_cast hj)
    (sub_nonneg.mpr hr)
  linarith

theorem exit_upper (X Z : Experiment) {R b c : ℝ} (hb : 0 < b) (hr : b < R)
    (hx : Estimates X (log R) c)
    (hz : ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop,
      Z B ε n ≤ X B (2*ε) n + tail b (X B (2*ε)) n) :
    ∀ a > c, EventuallyBelow Z (log R) a := by
  intro a ha
  obtain ⟨d,hd,hd'⟩ := exists_between ha
  have hlim : Tendsto (fun B : ℝ => log R + d/B^2) atTop (𝓝 (log R)) := by
    simpa using (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (a := d)
        (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))))
  have he := hlim.eventually_const_lt (log_lt_log hb hr)
  filter_upwards [he,hx.upper d hd,hz,eventually_gt_atTop (0:ℝ)] with B hB h1 h2 hp
  filter_upwards [widen.eventually h1,h2] with ε hε hz'
  obtain ⟨C,hC,h⟩ := all_times hε
  let x := exp (log R + d/B^2)
  have hxx : b < x := (log_lt_iff_lt_exp hb).mp hB
  have hpos : 0 < C + C/(x-b) := add_pos hC (div_pos hC (sub_pos.mpr hxx))
  have hs : log R + d/B^2 < log R + a/B^2 := by gcongr
  filter_upwards [hz',upper_price (Clock.delay 0) (Cost.constant hpos) hs] with n hn hu
  refine hn.trans (le_trans (add_le_add (h n) (first_exit hC hb.le hxx h n)) ?_)
  rw [← add_mul,← exp_nat_mul]
  exact hu

end RenewableSelfRevision.Formation
