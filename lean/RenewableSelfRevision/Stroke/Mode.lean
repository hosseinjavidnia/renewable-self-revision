import RenewableSelfRevision.Stroke.Angle

/-! Exact tridiagonal calculation, keeping both unequal boundary rows. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable (k : ℝ)

def wave (B : ℕ) (k x : ℝ) := sin (((B:ℝ)+1-x)*k)

def mode (k : ℝ) (i : Fin (B+1)) := ratio ρ s ^ i.val * wave B k i.val

theorem mode_pos (hk : k ∈ Set.Icc (low B) (high B)) : 0 < mode ρ s k i := by
  refine mul_pos (pow_pos (ratio_pos ρ s) _) (sin_pos_of_pos_of_lt_pi ?_ ?_)
  · exact mul_pos (by have : (i.val:ℝ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
                      linarith) (interior hk).1
  · have hh := interior hk
    nlinarith [Nat.cast_nonneg (α:=ℝ) i.val]

theorem wave_sum (B : ℕ) (x : ℝ) : wave B k (x+1) + wave B k (x-1) =
    2 * cos k * wave B k x := by
  unfold wave
  rw [show ((B:ℝ)+1-(x+1))*k = (B+1-x)*k-k by ring,
      show ((B:ℝ)+1-(x-1))*k = (B+1-x)*k+k by ring, sin_sub,sin_add]
  ring

theorem illegal_step :
    (if i.val < B then right ρ s*mode ρ s k (advance i true) else 0) =
    scale ρ s * ratio ρ s ^ i.val * wave B k (i.val+1) := by
  by_cases h : i.val < B
  · rw [if_pos h,mode]
    have he : (advance i true).val = i.val+1 := min_eq_right h
    rw [he,Nat.cast_succ,pow_succ',← mul_assoc,← mul_assoc,ident1]
  · have h' : i.val = B := by omega
    rw [if_neg h,h']
    simp [wave]

theorem legal_receipt (hi : i.val ≠ 0) :
    left ρ s*mode ρ s k (advance i false) =
    scale ρ s * ratio ρ s ^ i.val * wave B k (i.val-1) := by
  rw [mode]
  have he : (advance i false).val = i.val-1 := rfl
  rw [he,Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one,← ident2,← mul_assoc,
    mul_assoc (scale ρ s),← pow_succ',Nat.sub_add_cancel (by omega)]

theorem mode_op {q : ℝ} (hb : sin (((B:ℝ)+2)*k) = q*sin (((B:ℝ)+1)*k)) :
    ((device ρ B).tilt mark s).op (mode ρ s k) i =
    2*scale ρ s*cos k*mode ρ s k i +
      if i.val = 0 then (left ρ s-scale ρ s*q)*mode ρ s k i else 0 := by
  rw [op_device,illegal_step]
  have ht := wave_sum k B i.val
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    have hh : advance i false = i := by ext; simp [advance,hi]
    rw [hh]
    have hj : wave B k ((i.val:ℝ)-1) = q*wave B k i.val := by
      simp only [wave,hi,Nat.cast_zero,sub_zero,show (B:ℝ)+1-(0-1) = B+2 by ring,hb]
    rw [hj] at ht
    simp only [mode,hi,pow_zero,one_mul,Nat.cast_zero] at *
    linear_combination scale ρ s * ht
  · rw [if_neg hi,add_zero,legal_receipt ρ s i k hi,← mul_add,ht,mode]
    ring

end RenewableSelfRevision.Stroke
