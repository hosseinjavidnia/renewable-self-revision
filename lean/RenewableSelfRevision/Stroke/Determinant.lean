import RenewableSelfRevision.Stroke.Minor
import RenewableSelfRevision.Stroke.Angle

/-! Characteristic determinant and its exact trigonometric factor. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable (d q k : ℝ) (n : ℕ)

def wavelet (k : ℝ) (n : ℕ) := sin (n*k)

theorem trig_rec :
    wavelet k (n+2) = 2*cos k*wavelet k (n+1)-wavelet k n := by
  let x := ((n:ℝ)+1)*k
  have he : sin (x+k) = 2*cos k*sin x-sin (x-k) := by rw [sin_add,sin_sub]; ring
  rw [show x+k = ((n+2:ℕ):ℝ)*k by unfold x; push_cast; ring,
    show x-k = (n:ℝ)*k by unfold x; ring] at he
  simpa only [wavelet,Nat.cast_succ,x] using he

def remnant (q k : ℝ) (n : ℕ) := wavelet k (n+1)-q*wavelet k n

theorem remnant_rec :
    remnant q k (n+2) = 2*cos k*remnant q k (n+1)-remnant q k n := by
  unfold remnant
  linear_combination trig_rec k (n+1) - q*trig_rec k n

theorem minor_eval :
    minor (2*d*cos k) (d*q) d n * sin k = d^n * remnant q k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [minor_zero,remnant,wavelet]
  | one => simp [minor_one,remnant,wavelet,sin_two_mul]; ring
  | more n h0 h1 =>
    rw [recurrence,sub_mul,mul_assoc,mul_assoc (d^2),h0,h1,remnant_rec]
    simp only [pow_succ]
    ring

theorem minor_iff (hk : k ∈ Set.Icc (low B) (high B)) :
    minor (2*scale ρ s*cos k) (left ρ s) (scale ρ s) (B+1) = 0 ↔
      sin (((B:ℝ)+2)*k) = ratio ρ s*sin (((B:ℝ)+1)*k) := by
  have ht := interior hk
  have hs : 0 < sin k :=
    sin_pos_of_pos_of_lt_pi ht.1 (by nlinarith [Nat.cast_nonneg (α:=ℝ) B,ht.1,ht.2])
  have he := minor_eval (scale ρ s) (ratio ρ s) k (B+1)
  rw [ident2] at he
  rw [← mul_eq_zero_iff_right hs.ne',he,mul_eq_zero_iff_left (pow_pos (scale_pos ρ s) _).ne']
  simp only [remnant,wavelet,Nat.cast_succ,show (B:ℝ)+1+1 = B+2 by ring,sub_eq_zero]

end RenewableSelfRevision.Stroke
