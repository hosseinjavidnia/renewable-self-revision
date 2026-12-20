import RenewableSelfRevision.Remote.Correlation
import RenewableSelfRevision.Robin.Rates

/-! The distance to the wall in the current direction is zero on valid
states whose next move is certain to die. Use the one-step mass as the
comparison vector. This keeps both possible initial directions. -/
noncomputable section
namespace RenewableSelfRevision.Remote
open Finset Filter Real
open scoped Classical Topology

def dist (B : ℕ) (z : ℤ) (s : Bool) := if s then (B:ℤ)-z else z
def wave (B : ℕ) (k : ℝ) (z : ℤ) (s : Bool) :=
  if valid B z then sin (dist B z s * k) else 0
def root (B : ℕ) (p k : ℝ) := (1-p)*cos k - p*cos ((B+1)*k)
structure Mode (B : ℕ) (p k : ℝ) : Prop where
  capacity : 0 < B
  exchange : 0 ≤ p
  stay : p ≤ 1
  left : 0 < k
  right : ((B:ℝ)+1)*k < π
  match_sine : p*sin ((B+1)*k) = (1-p)*sin k
  pos : 0 < root B p k

variable {B : ℕ} {p k : ℝ} {z : ℤ} {s : Bool}

theorem live (hz : valid B z) : valid B (z+use s) ↔ 0 < dist B z s := by
  cases s <;> simp [use,dist,valid] at hz ⊢ <;> omega

theorem lengths (hz : valid B z) (s : Bool) : 0 ≤ dist B z s ∧ dist B z s ≤ B := by
  cases s <;> simp [dist,valid] at hz ⊢ <;> omega

theorem Mode.sine_pos (h : Mode B p k) {j : ℤ} (hj : 0 < j) (hj' : j ≤ B) :
    0 < sin (j*k) := by
  have ht := h.left
  have hl : (j:ℝ) ≤ B := by exact_mod_cast hj'
  exact sin_pos_of_pos_of_lt_pi (by positivity)
    ((mul_lt_mul_of_pos_right (show (j:ℝ) < B+1 by linarith) ht).trans h.right)

theorem wave_le (B : ℕ) (k : ℝ) (z : ℤ) (s : Bool) : wave B k z s ≤ 1 := by
  unfold wave
  split
  · exact sin_le_one _
  exact zero_le_one

theorem Mode.step (h : Mode B p k) (z : ℤ) (s : Bool) :
    (if valid B z then (1-p)*wave B k (z+use s) s + p*wave B k (z+use s) (!s) else 0)
      = root B p k * wave B k z s := by
  by_cases hz : valid B z
  · by_cases hv : valid B (z+use s)
    · have h1 : dist B (z+use s) s = dist B z s - 1 := by
        cases s <;> simp [dist,use] <;> omega
      have h2 : dist B (z+use s) (!s) = (B:ℤ)+1 - dist B z s := by
        cases s <;> simp [dist,use] <;> omega
      simp only [wave,hv,hz,if_true,h1,h2,Int.cast_sub,Int.cast_one,Int.cast_add,
        Int.cast_natCast,sub_mul,one_mul,sin_sub,root]
      linear_combination cos (dist B z s * k) * h.match_sine
    have he := mt (live hz).mpr hv
    have he' : dist B z s = 0 := le_antisymm (not_lt.mp he) (lengths hz s).1
    simp [hz,hv,wave,he']
  simp [hz,wave]

theorem Mode.compare (h : Mode B p k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z s, band p B z s 1 ≤ C * wave B k z s := by
  have hB := h.capacity
  obtain ⟨j,hj,hmin⟩ := exists_min_image (Icc (1:ℤ) B) (fun d => sin (d*k))
    ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  have hs := h.sine_pos (j:=j) (by omega) h2
  refine ⟨_,inv_pos.mpr hs,fun z s => ?_⟩
  rw [band_next,band_zero,band_zero,wave]
  by_cases hz : valid B z
  · obtain ⟨hl,hu⟩ := lengths hz s
    by_cases hv : valid B (z+use s)
    · have hh := (live hz).mp hv
      simp only [hz,hv,if_true,mul_one,sub_add_cancel]
      rw [le_inv_mul_iff₀ hs,mul_one]
      exact hmin _ (mem_Icc.mpr ⟨by omega,hu⟩)
    have he := mt (live hz).mpr hv
    have he' : dist B z s = 0 := by omega
    simp [hz,hv,he']
  simp [hz]

theorem Mode.iterate (h : Mode B p k) {f : ℤ → Bool → ℕ → ℝ} (a : ℝ)
    (hf : ∀ z s n, f z s (n+1) = if valid B z then
      (1-p)*f (z+use s) s n + p*f (z+use s) (!s) n else 0)
    (h0 : ∀ z s, f z s 0 ≤ a * wave B k z s) (z : ℤ) (s : Bool) (n : ℕ) :
    f z s n ≤ a * root B p k ^ n * wave B k z s := by
  induction n generalizing z s with
  | zero => simpa using h0 z s
  | succ n ih =>
    rw [hf,pow_succ,←mul_assoc,mul_assoc (a * root B p k ^ n),←h.step]
    split
    · refine (add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (sub_nonneg.mpr h.stay))
        (mul_le_mul_of_nonneg_left (ih _ _) h.exchange)).trans ?_
      exact le_of_eq (by ring)
    simp

theorem Mode.lower (h : Mode B p k) (z : ℤ) (s : Bool) (n : ℕ) :
    root B p k ^ n * wave B k z s ≤ band p B z s n := by
  have hh := h.iterate (f:=fun z s m => -band p B z s m) (-1) (by
    intro w t m
    simp only [band_next]
    split <;> ring) (by
    intro w t
    simp only [band_zero,neg_one_mul,neg_le_neg_iff]
    split
    · exact wave_le _ _ _ _
    next hn => simp [wave,hn]) z s n
  linarith

end RenewableSelfRevision.Remote
