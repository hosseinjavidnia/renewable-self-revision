import RenewableSelfRevision.Stroke.Determinant
import RenewableSelfRevision.Stroke.Interpolation

/-! Strict decrease on the entire claimed bracket. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable {x y : ℝ} {n : ℕ}

def bracket (x y : ℝ) (n : ℕ) :=
  wavelet x (n+1)*wavelet y n - wavelet y (n+1)*wavelet x n

theorem bracket_step (x y : ℝ) (n : ℕ) :
    bracket x y (n+1) = bracket x y n +
      2*(cos x-cos y)*wavelet x (n+1)*wavelet y (n+1) := by
  unfold bracket
  rw [trig_rec,trig_rec]; ring

theorem bracket_pos (hx : 0 < x) (h : x < y) (hn : ((n:ℝ)+1)*y < π) :
    0 < bracket x y (n+1) := by
  have hp := hx.trans h
  have hy : y < π := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hc := cos_lt_cos_of_nonneg_of_le_pi hx.le hy.le h
  induction n with
  | zero =>
    rw [bracket_step]
    have hu := sin_pos_of_pos_of_lt_pi hx (h.trans hy)
    have hv := sin_pos_of_pos_of_lt_pi hp hy
    simp only [bracket,wavelet,Nat.cast_succ,Nat.cast_zero,zero_add,zero_mul,one_mul,
      sin_zero,mul_zero,sub_zero]
    have := sub_pos.mpr hc
    positivity
  | succ n ih =>
    rw [bracket_step]
    rw [Nat.cast_succ] at hn
    refine add_pos (ih (by linarith)) ?_
    have h1 : 0 < wavelet y (n+1+1) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by rw [Nat.cast_succ,Nat.cast_succ]; exact hn)
    have h2 : 0 < wavelet x (n+1+1) := by
      apply sin_pos_of_pos_of_lt_pi (by positivity)
      rw [Nat.cast_succ,Nat.cast_succ]
      exact (mul_lt_mul_of_pos_left h (by positivity : 0 < (n:ℝ)+1+1)).trans hn
    have := sub_pos.mpr hc
    positivity

def quotient (B : ℕ) (x : ℝ) := sin (((B:ℝ)+2)*x) / sin (((B:ℝ)+1)*x)

theorem decreasing (B : ℕ) : StrictAntiOn (quotient B) (Set.Icc (low B) (high B)) := by
  intro x hx y hy h
  have hx' := interior hx
  have hy' := interior hy
  have hu := sin_pos_of_pos_of_lt_pi (by have := hx'.1; positivity) hx'.2
  have hv := sin_pos_of_pos_of_lt_pi (by have := hy'.1; positivity) hy'.2
  have ht := bracket_pos hx'.1 h hy'.2
  simp only [bracket,wavelet,Nat.cast_succ,show (B:ℝ)+1+1 = B+2 by ring] at ht
  exact (div_lt_div_iff₀ hv hu).mpr (sub_pos.mp ht)

theorem characteristic (hs : 0 ≤ s) (hx : x ∈ Set.Icc (low B) (high B)) :
    minor (2*scale ρ s*cos x) (left ρ s) (scale ρ s) (B+1) = 0 ↔
      x = angle ρ B s := by
  rw [minor_iff ρ s x hx]
  refine ⟨fun h => (decreasing B).injOn hx (angle_mem ρ s B) ?_,
    fun h => h.symm ▸ boundary ρ s B hs⟩
  have ht (z) (hz : z ∈ Set.Icc (low B) (high B)) :
      sin (((B:ℝ)+1)*z) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by have := (interior hz).1; positivity) (interior hz).2).ne'
  unfold quotient
  rw [h,boundary ρ s B hs,mul_div_cancel_right₀ _ (ht _ hx),
    mul_div_cancel_right₀ _ (ht _ (angle_mem ρ s B))]

end RenewableSelfRevision.Stroke
