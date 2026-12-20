import RenewableSelfRevision.Predictor.Poisson

open Real
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- Only the measured node powers the decision circuit. -/
def reading (C : ℝ) (threshold w : ℕ) (joined : Bool) : Option ℝ :=
  if joined ∧ threshold ≤ w then some (w / C) else none

theorem node {C x y : ℝ} {w w' q : ℕ} {a b : Bool}
    (hc : 0 < C) (h : reading C q w a = some x) (h' : reading C q w' b = some y) :
    a = true ∧ b = true ∧ q ≤ w ∧ q ≤ w' ∧
    C*(y-x) = (w':ℝ) - w ∧ (x < y ↔ w < w') := by
  simp only [reading] at h h'
  split at h <;> [skip; contradiction]
  split at h' <;> [skip; contradiction]
  rename_i ha hb
  obtain rfl := Option.some.inj h
  obtain rfl := Option.some.inj h'
  refine ⟨ha.1,hb.1,ha.2,hb.2,?_,?_⟩
  · field_simp
  rw [div_lt_div_iff_of_pos_right hc, Nat.cast_lt]

@[simp] theorem sever (C : ℝ) (q w : ℕ) : reading C q w false = none := by simp [reading]

namespace Shunt

/-- Total weight of surviving words, each ring weighted by its rate.
h is initial damage (absorption at h+1), W the packet cap. At entry to
the recursion, r repairs, d additional damages, w packets. Live iff d ≤ r.
A deactivated reaction still has its potential ticks. -/
def live (a b c : ℝ) (h W : ℕ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 1
  | n+1, r, d, w =>
      a * (if d < r then live a b c h W n r (d+1) w else 0) +
      b * (if r < h+d ∧ 0 < w then live a b c h W n (r+1) d (w-1)
           else live a b c h W n r d w) +
      c * live a b c h W n r d (min W (w+1))

variable {a b c t : ℝ} {h W : ℕ}

theorem bounds (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h W n r d w : ℕ) :
    live a b c h W n r d w ∈ Set.Icc (0:ℝ) ((a+b+c)^n) := by
  induction n generalizing r d w with
  | zero => simp [live]
  | succ n ih =>
    rw [Set.mem_Icc, live, pow_succ', add_mul, add_mul]
    have hn : 0 ≤ (a+b+c)^n := by positivity
    constructor
    · refine add_nonneg (add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_))
        (mul_nonneg hc (ih ..).1)
      · split <;> [exact (ih ..).1; exact le_rfl]
      split <;> exact (ih ..).1
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ ha)
      (mul_le_mul_of_nonneg_left ?_ hb)) (mul_le_mul_of_nonneg_left (ih ..).2 hc)
    · split <;> [exact (ih ..).2; exact hn]
    split <;> exact (ih ..).2

/-- State order is on repairs and repairs plus remaining work.
The order on work alone is unnecessary, even with repeated spill at capacity. -/
theorem order (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h W n d : ℕ)
    {r R w u : ℕ} (hr : r ≤ R) (hw : r+w ≤ R+u) :
    live a b c h W n r d w ≤ live a b c h W n R d u := by
  induction n generalizing d r R w u with
  | zero => simp [live]
  | succ n ih =>
    rw [live,live]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ ha)
      (mul_le_mul_of_nonneg_left ?_ hb)) (mul_le_mul_of_nonneg_left (ih d hr (by omega)) hc)
    · split <;> split
      · exact ih _ hr hw
      · omega
      · exact (bounds ha hb hc ..).1
      exact le_rfl
    split <;> split <;> apply ih <;> omega

/-- The subfamily of coupled words with no arrivals already supplies this gain. -/
theorem no_input_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h W n d : ℕ)
    {r R w u : ℕ} (hr : r ≤ R) (hw : r+w ≤ R+u) :
    live a b 0 h W n R d u - live a b 0 h W n r d w ≤
    live a b c h W n R d u - live a b c h W n r d w := by
  induction n generalizing d r R w u with
  | zero => simp [live]
  | succ n ih =>
    rw [live,live,live,live,add_sub_add_comm, add_sub_add_comm (a*_+b*_), zero_mul, zero_mul,
      sub_zero,add_zero]
    refine le_add_of_le_of_nonneg ?_ (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (order ha hb hc h W n d hr (by omega)) hc))
    rw [add_sub_add_comm,add_sub_add_comm (a*_),← mul_sub,←mul_sub,←mul_sub,←mul_sub]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha) (mul_le_mul_of_nonneg_left ?_ hb)
    · split <;> split
      · exact ih _ hr hw
      · simp only [sub_zero]
        clear ih
        induction n generalizing R d u with
        | zero => simp [live]
        | succ n ih =>
          rw [live, live, zero_mul, add_zero]
          refine le_add_of_le_of_nonneg (add_le_add (mul_le_mul_of_nonneg_left ?_ ha)
              (mul_le_mul_of_nonneg_left ?_ hb)) (mul_nonneg hc (bounds ha hb hc ..).1)
          · split <;> [apply ih <;> omega; exact le_rfl]
          split <;> apply ih <;> omega
      · omega
      exact le_rfl
    split <;> split <;> apply ih <;> omega


/-- With the repair actuator permanently disconnected, packet arrival
cannot improve survival. With c = 0 and no packets the same formula
holds even when b is positive. -/
theorem severed (a c : ℝ) (h W n d w : ℕ) :
    live a 0 c h W n d d w = c^n := by
  induction n generalizing w with
  | zero => simp [live]
  | succ n ih => simp [live,ih,pow_succ']

theorem empty (a b : ℝ) (h W n d : ℕ) :
    live a b 0 h W n d d 0 = b^n := by
  induction n with
  | zero => simp [live]
  | succ n ih => simp [live,ih,pow_succ']

theorem repaired (a b : ℝ) (h W n : ℕ) :
    b * live a b 0 h W n 1 0 0 = b^(n+1) + n*a*b^n := by
  induction n with
  | zero => simp [live]
  | succ n ih =>
    rw [live,if_pos (by decide), if_neg (by simp), empty, zero_mul, add_zero,ih]
    push_cast
    ring

theorem single (a b : ℝ) (hh : 0 < h) (W n : ℕ) :
    live a b 0 h W (n+1) 0 0 1 - live a b 0 h W (n+1) 0 0 0 = n*a*b^n := by
  rw [empty,live, if_neg (by decide), if_pos ⟨by omega, by decide⟩,
    Nat.sub_self,repaired, zero_mul, mul_zero, zero_add,add_zero,add_sub_cancel_left]

end Shunt
end RenewableSelfRevision.Hardware

