import RenewableSelfRevision.Entry.Attach
import RenewableSelfRevision.Entry.Clock

/-! Round chunk allocations down in multiples of the modulus. The
remaining number of steps is sublinear. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {ι : Type*} [Fintype ι] (M k : ℕ) (r : ι → ℝ) (N : ι → ℕ)

def runs (n : ℕ) (b : ι) := M * ⌊(r b / M) * (n-k : ℕ)⌋₊

def used (n : ℕ) := ∑ b, runs M k r n b * N b

omit [Fintype ι] in
theorem runs_limit (hm : 0 < M) (hr : ∀ b, 0 ≤ r b) (b : ι) :
    Tendsto (fun n : ℕ => (runs M k r n b : ℝ)/n) atTop (𝓝 (r b)) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (Clock.delay k).cofinal
  have h := ((tendsto_nat_floor_mul_div_atTop (div_nonneg (hr b) hp.le)).comp ht).mul
    (Clock.delay k).ratio
  have he := h.const_mul (M:ℝ)
  rw [mul_one,mul_div_cancel₀ _ hp.ne'] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  change M * ((⌊r b / M * ((n-k:ℕ):ℝ)⌋₊:ℝ) / (n-k:ℕ) * (((n-k:ℕ):ℝ)/n)) = _
  rw [runs,Nat.cast_mul]
  have hh : ((n-k:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  field_simp

theorem allocation (hm : 0 < M) (hr : ∀ b, 0 ≤ r b) (g : ι → ℝ) :
    Tendsto (fun n : ℕ => (∑ b, (runs M k r n b : ℝ)*g b)/n) atTop (𝓝 (∑ b, r b*g b)) := by
  have h := tendsto_finset_sum univ (fun b _ => (runs_limit M k r hm hr b).mul_const (g b))
  exact h.congr (fun n => by simp only [sum_div,div_mul_eq_mul_div])

theorem fits (hm : 0 < M) (hr : ∀ b, 0 ≤ r b) (h : ∑ b, r b * N b = 1) (n : ℕ) :
    used M k r N n ≤ n-k := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have he (b : ι) : (runs M k r n b : ℝ) ≤ r b * (n-k:ℕ) := by
    rw [runs,Nat.cast_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (div_nonneg (hr b) hp.le) (Nat.cast_nonneg _))) hp.le) ?_
    rw [←mul_assoc,mul_div_cancel₀ _ hp.ne']
  have hh := sum_le_sum (s := univ) (fun b _ =>
    mul_le_mul_of_nonneg_right (he b) (Nat.cast_nonneg (N b)))
  simp_rw [mul_right_comm (r _) ((n-k:ℕ):ℝ),←sum_mul,h,one_mul] at hh
  unfold used
  exact_mod_cast hh

theorem leftover_limit (hm : 0 < M) (hr : ∀ b, 0 ≤ r b) (h : ∑ b, r b * N b = 1) :
    Tendsto (fun n : ℕ => ((n-k-used M k r N n:ℕ):ℝ)/n) atTop (𝓝 0) := by
  have he := allocation M k r hm hr (fun b => (N b:ℝ))
  rw [h] at he
  have ht := (Clock.delay k).ratio.sub he
  rw [sub_self] at ht
  exact ht.congr (fun n => by
    rw [Nat.cast_sub (fits M k r N hm hr h n),sub_div,used,Nat.cast_sum]
    simp only [Nat.cast_mul])

theorem leftover_dvd
    {n : ℕ} (hn : k ≤ n) (ha : Nat.ModEq M k n) :
    M ∣ n-k-used M k r N n := by
  have h1 := (Nat.modEq_iff_dvd' hn).mp ha
  have h2 : M ∣ used M k r N n := Finset.dvd_sum fun b _ =>
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact Nat.dvd_sub h1 h2

end RenewableSelfRevision.Entry
