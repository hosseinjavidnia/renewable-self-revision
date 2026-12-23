import RenewableSelfRevision.Paired.Moments
import RenewableSelfRevision.Paired.FourPaths

/-! Rule C on a fixed sequence of offers. Sampling the flips after fixing
the word is valid here because the stock test never reads the flip. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Triangle

/-- Average over exactly n independent flips with probability 1/4. -/
def overFlips : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => flipMean fun z => overFlips n (fun zs => f (z :: zs))

theorem flips_affine (n : ℕ) (a b : ℝ) (f : List Bool → ℝ) :
    overFlips n (fun zs => a + b * f zs) = a + b * overFlips n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [overFlips, overFlips]
    dsimp only [flipMean]
    rw [ih (fun zs => f (false :: zs)), ih (fun zs => f (true :: zs))]
    ring

def noisyCount (w : List Act) (zs : List Bool) : ℝ :=
  (List.zipWith noisyRevision w zs).sum

theorem noisy_count_mean (w : List Act) :
    overFlips w.length (noisyCount w) = w.length / 4 + fourCount false w / 2 := by
  induction w with
  | nil => simp [overFlips, noisyCount, fourCount]
  | cons a w ih =>
    have step (z : Bool) :
        overFlips w.length (fun zs => noisyCount (a :: w) (z :: zs)) =
          noisyRevision a z + overFlips w.length (noisyCount w) := by
      simpa [noisyCount] using flips_affine w.length (noisyRevision a z) 1 (noisyCount w)
    rw [List.length_cons, overFlips, flipMean, step, step, ih]
    simp only [fourCount, List.map_cons, List.sum_cons, noisyRevision, Bool.false_eq_true,
      if_false, if_true, Nat.cast_add, Nat.cast_one]
    ring

def noisyShortfall (B : ℕ) (w : List Act) (zs : List Bool) : ℝ :=
  B * (1/2 - noisyCount w zs / w.length)

/-- Conditional on any nonempty word, the mean shortfall for C is half of A's.
This is an expectation over flips, not an equality of individual counts. -/
theorem noisy_shortfall_mean (B : ℕ) {w : List Act} (hw : 0 < w.length) :
    overFlips w.length (noisyShortfall B w) = fourShortfall false B w / 2 := by
  have hn : (w.length : ℝ) ≠ 0 := by positivity
  have h : noisyShortfall B w = fun zs =>
      (B : ℝ)/2 + (-(B : ℝ)/w.length) * noisyCount w zs := by
    funext zs
    unfold noisyShortfall
    ring
  rw [h, flips_affine, noisy_count_mean, fourShortfall]
  field_simp
  ring

def noisyProjection (B : ℕ) (w : List Act) : ℝ :=
  let u := fourRejected full w
  (B : ℝ) / w.length * project (weights .C) (u.1, u.2)

theorem noisy_projection_half (B : ℕ) (w : List Act) :
    noisyProjection B w = fourProjection false B w / 2 := by
  simp [noisyProjection, fourProjection, project, weights, fourWeights]
  ring

/-- The gap bound applies to the flip average with population weights. -/
theorem noisy_mean_gap_bound {B : ℕ} {w : List Act}
    (h : survives B full w) (hw : 0 < w.length) :
    |noisyProjection B w - overFlips w.length (noisyShortfall B w)| ≤
      (B : ℝ)^2 / (4 * w.length) := by
  rw [noisy_projection_half, noisy_shortfall_mean B hw, ← sub_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ((B : ℝ)^2 / (2 * w.length)) / 2 :=
      div_le_div_of_nonneg_right (four_gap_bound false h hw) (by norm_num)
    _ = _ := by rw [div_div]; ring

end RenewableSelfRevision.Paired
