import RenewableSelfRevision.Hardware.Bars
import RenewableSelfRevision.Learning.Hazard
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Set Filter Topology RenewableSelfRevision.Learning
noncomputable section
namespace RenewableSelfRevision.Hardware

variable {s L δ p k b r ε : ℝ} {n : ℕ}

theorem fitting (hp : p ∈ Icc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) (hn : 2 ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ |p - m/n| ≤ radius δ n / 2 := by
  obtain ⟨hl,hu⟩ := hp
  obtain ⟨hd,hδ⟩ := hd
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  let m := ⌊p*n⌋₊
  have hm : (m:ℝ) ≤ p*n := Nat.floor_le (by positivity)
  have he : (m:ℝ) ≤ n := hm.trans (mul_le_of_le_one_left h0.le hu)
  refine ⟨m,by exact_mod_cast he,?_⟩
  have hl' : 1 ≤ log (2*n*((n:ℝ)+1)/δ) := by
    rw [le_log_iff_exp_le (by positivity),le_div_iff₀ hd]
    nlinarith [exp_one_lt_d9,mul_le_of_le_one_right (exp_pos 1).le hδ]
  have hw : (2:ℝ)/n ≤ radius δ n := by
    rw [radius,le_sqrt (by positivity) (by positivity)]
    field_simp
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h0).mpr hm))]
  have hh : p - m/n < 1 / (n:ℝ) := by
    have hc : p*n < m+1 := Nat.lt_floor_add_one _
    field_simp
    linarith
  rw [show (1:ℝ)/n = (2/n)/2 by ring] at hh
  linarith

def bucket (D j : ℕ) := (j:ℝ) / D

/-- D is a timer choice, j is the observed bucket. A single uniform
grid works for every r with r ≤ sD, including a mean exactly on a tick. -/
theorem timer {D : ℕ} (hs : 0 < s) (hu : s ≤ 1/4) (hr : 0 < r)
    (hd : r ≤ s*D) :
    ∃ j : ℕ, (0 < bucket D j ∧ bucket D j < bucket D (j+1)) ∧
      1/r ∈ Icc (bucket D j) (bucket D (j+1)) ∧
      (∀ a ∈ Icc (bucket D j) (bucket D (j+1)), r*a ∈ Icc (1-s) (1+s)) := by
  have hD := pos_of_mul_pos_right (hr.trans_le hd) hs.le
  let j := ⌊(D:ℝ)/r⌋₊
  have hj : (j:ℝ)*r ≤ D := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have hk : (D:ℝ) < ((j:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hj' : (0:ℝ) < j := pos_of_mul_pos_left (by nlinarith : 0 < (j:ℝ)*r) hr.le
  refine ⟨j,?_,?_,?_⟩
  · simp only [bucket,Nat.cast_succ]
    exact ⟨div_pos hj' hD,(div_lt_div_iff_of_pos_right hD).mpr (by linarith)⟩
  · simp only [bucket,Nat.cast_succ,mem_Icc,div_le_div_iff₀ hD hr,div_le_div_iff₀ hr hD]
    constructor <;> linarith
  intro a ha
  simp only [bucket,Nat.cast_succ,mem_Icc,div_le_iff₀ hD,le_div_iff₀ hD] at ha
  obtain ⟨ha,hb⟩ := ha
  constructor
  · apply (mul_le_mul_iff_left₀ hD).mp
    linarith [mul_le_mul_of_nonneg_left ha hr.le]
  apply (mul_le_mul_iff_left₀ hD).mp
  linarith [mul_le_mul_of_nonneg_left hb hr.le]

theorem bucket_chance {u v : ℝ} (hk : 0 < k) (hb : 0 < b) (hu : u < v) :
    0 < repair k b v - repair k b u := by
  rw [repair_eq _ _ _ (by positivity),repair_eq _ _ _ (by positivity),sub_pos]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_left hu (by positivity)))) _) (by positivity)

theorem measured_exposure (s u v : ℝ)
    (h : ∀ a ∈ Icc u v, r*a ∈ Icc (1-s) (1+s))
    {a : ℝ} (ha : a ∈ Icc (n*u) (n*v)) :
    r*a ∈ Icc ((1-s)*n) ((1+s)*n) := by
  by_cases hn : n = 0
  · subst n
    simp at ha
    simp [ha]
  have hh : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have he := h (a/n) ⟨(le_div_iff₀ hh).mpr ((mul_comm ..).le.trans ha.1),
    (div_le_iff₀ hh).mpr (ha.2.trans_eq (mul_comm ..))⟩
  rw [mem_Icc,←mul_div_assoc,le_div_iff₀ hh,div_le_iff₀ hh] at he
  exact he

end RenewableSelfRevision.Hardware

