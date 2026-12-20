import RenewableSelfRevision.Report.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical

def width (v : ℝ) := 5 * Nat.sqrt ⌊v⌋₊ / 4 + 6

theorem width_lower {v : ℝ}  :
    1.25 * Real.sqrt v + 3.75 ≤ width v := by
  let r := Nat.sqrt ⌊v⌋₊
  have hn : ⌊v⌋₊+1 ≤ (r+1)*(r+1) := Nat.lt_succ_sqrt _
  have hx : (⌊v⌋₊:ℝ)+1 ≤ (r+1:ℝ)*(r+1:ℝ) := by exact_mod_cast hn
  have hy : Real.sqrt v ≤ (r:ℝ)+1 := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [sq]
    exact (Nat.lt_floor_add_one v).le.trans hx
  have hi : 5*r ≤ 4*(5*r/4)+3 := by omega
  have hz : (5:ℝ)*r ≤ 4*(↑(5*r/4:ℕ):ℝ)+3 := by exact_mod_cast hi
  change _ ≤ (↑(5*r/4+6:ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_ofNat]
  linarith

theorem first_tile {v d : ℝ} (hv : 0 ≤ v) (hd : 1.25*Real.sqrt v+3 ≤ d) :
    log 2 < d*(d-1)/(2*(v+d+1)) := by
  have hs := Real.sqrt_nonneg v
  have h : 0 < 2*(v+d+1) := by linarith
  apply Real.log_two_lt_d9.trans
  rw [lt_div_iff₀ h]
  nlinarith [Real.sq_sqrt hv, sq_nonneg (Real.sqrt v),
    mul_nonneg (sub_nonneg.mpr hd) (show (0:ℝ) ≤ d+1.25*Real.sqrt v+0.6 by linarith)]

theorem tile_envelope {v d t : ℝ} {j : ℕ} (hv : 0 ≤ v) (hd : 1.25*Real.sqrt v+3 ≤ d)
    (hj : 0 < j) (ht : j*d ≤ t) :
    (j:ℝ)*log 2 ≤ t*(t-1)/(2*(v+t+1)) := by
  have h : 1 < d := by linarith [Real.sqrt_nonneg v]
  have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : d ≤ t := le_trans (le_mul_of_one_le_left (by linarith) h₁) ht
  have h₃ : 0 < 2*(v+d+1) := by linarith
  have h₄ : 0 < 2*(v+t+1) := by linarith
  have hh : (d-1)/(2*(v+d+1)) ≤ (t-1)/(2*(v+t+1)) := by
    rw [div_le_div_iff₀ h₃ h₄]
    nlinarith
  calc
    _ ≤ j*(d*(d-1)/(2*(v+d+1))) :=
      mul_le_mul_of_nonneg_left (first_tile hv hd).le (Nat.cast_nonneg _)
    _ = (j*d)*((d-1)/(2*(v+d+1))) := by ring
    _ ≤ t*((t-1)/(2*(v+t+1))) := mul_le_mul ht hh
      (div_nonneg (by linarith) h₃.le) (by linarith)
    _ = _ := by ring

theorem accept_le {n m k j : ℕ} {p d : ℝ} (hp : 0 < p) (hq : p < 1)
    (hm : nearMode n p m) (hmn : m ≤ n) (hkn : k ≤ n)
    (hd : 1.25*Real.sqrt (variance n p)+3 ≤ d) (ht : j*d ≤ |(k:ℝ)-m|) :
    (2:ℝ)^j * (mass n p k/mass n p m) ≤ 1 := by
  have h₀ : 0 < 1-p := by linarith
  have hv : 0 ≤ variance n p := by unfold variance; positivity
  have hl := (log_ratio hp hq hm hmn hkn).1
  have h : (j:ℝ) * log 2 ≤ -log (mass n p k/mass n p m) := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · simp only [Nat.cast_zero,zero_mul]
      rcases eq_or_ne k m with rfl|h
      · have : 0 < mass n p k := mass_pos hp hq hkn
        rw [div_self this.ne',Real.log_one,neg_zero]
      have hd' : (1:ℝ) ≤ |(k:ℝ)-m| := by
        rcases lt_or_gt_of_ne h with h|h
        · have hh : (k:ℝ)+1 ≤ m := by exact_mod_cast h
          linarith [neg_le_abs ((k:ℝ)-m)]
        · have hh : (m:ℝ)+1 ≤ k := by exact_mod_cast h
          linarith [le_abs_self ((k:ℝ)-m)]
      exact le_trans (div_nonneg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hd')) (by positivity)) hl
    exact (tile_envelope hv hd hj ht).trans hl
  have hmk := mass_pos hp hq hkn
  have hmm := mass_pos hp hq hmn
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_one]
  linarith

def index (k m : ℕ) := if k < m then m-1-k else k-m

theorem tiles_cover (k m d : ℕ) (hd : 0 < d) :
    ∃! q : ℕ × ℕ, index k m = q.1*d+q.2 ∧ q.2 < d := by
  refine ⟨(index k m/d,index k m%d),⟨(Nat.div_add_mod' _ _).symm,Nat.mod_lt _ hd⟩,?_⟩
  rintro ⟨j,r⟩ ⟨he,hr⟩
  have hh := (Nat.div_mod_unique (a:=index k m) (d:=j) (c:=r) hd).mpr
    ⟨by simpa only [add_comm,mul_comm] using he.symm,hr⟩
  exact Prod.ext hh.1.symm hh.2.symm

theorem index_le (k m : ℕ) :
    (index k m:ℝ) ≤ |(k:ℝ)-m| := by
  unfold index
  split_ifs with h
  · have hh : m-1-k ≤ m-k := by omega
    have hh' : (↑(m-1-k:ℕ):ℝ) ≤ ↑(m-k:ℕ) := by exact_mod_cast hh
    rw [Nat.cast_sub h.le] at hh'
    linarith [neg_le_abs ((k:ℝ)-m)]
  · rw [Nat.cast_sub (le_of_not_gt h)]
    exact le_abs_self _

def obtained (n m d j k : ℕ) (p : ℝ) :=
  (1 / ((2:ℝ)^(j+1) * (2*d))) * ((2:ℝ)^j * (mass n p k/mass n p m))

theorem cancel_tile (n m d j k : ℕ) (p : ℝ) :
    obtained n m d j k p = mass n p k / (4*d*mass n p m) := by
  unfold obtained
  rw [pow_succ]
  by_cases hd : (d:ℝ) = 0
  · simp [hd]
  by_cases hm : mass n p m = 0
  · simp [hm]
  field_simp
  ring

theorem binomial_total (n : ℕ) (p : ℝ) : ∑ k ∈ range (n+1), mass n p k = 1 := by
  calc
    _ = (p+(1-p))^n := by
      rw [add_pow]
      exact sum_congr rfl fun k _ => by unfold mass; ring
    _ = 1 := by simp

theorem conditional_law (n m d k : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (hmn : m ≤ n) (hd : 0 < d) :
    obtained n m d (index k m/d) k p /
      (∑ i ∈ range (n+1), obtained n m d (index i m/d) i p) = mass n p k := by
  have := mass_pos hp hq hmn
  simp_rw [cancel_tile,div_eq_mul_inv, ← Finset.sum_mul, binomial_total]
  field_simp

def wait (p u : ℝ) := ⌊log (1-u)/log (1-p)⌋₊+1

theorem wait_tail {p u : ℝ} (hp : 0 < p) (hq : p < 1) (hu : 0 ≤ u) (hv : u < 1) (n : ℕ) :
    n < wait p u ↔ 1-(1-p)^n ≤ u := by
  have hop : 0 < 1-p := by linarith
  have hou : 0 < 1-u := by linarith
  have h := Real.log_neg hop (by linarith)
  unfold wait
  rw [Nat.lt_succ_iff,Nat.le_floor_iff
    (div_nonneg_of_nonpos (Real.log_nonpos hou.le (by linarith)) h.le), le_div_iff_of_neg h,
    ← Real.log_pow, Real.log_le_log_iff hou (by positivity)]
  constructor <;> intro hh <;> linarith

theorem wait_skip {p u : ℝ} (hp : 0 < p) (hq : p < 1) (hu : 0 ≤ u) (hv : u < 1)
    (n : ℕ) (hs : n*p ≤ u) : n < wait p u := by
  rw [wait_tail hp hq hu hv]
  have h := one_add_mul_le_pow (a:=-p) (by linarith) n
  rw [← sub_eq_add_neg] at h
  linarith

end RenewableSelfRevision.Report

