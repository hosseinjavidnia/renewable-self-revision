import RenewableSelfRevision.Formation.History

open Real Set Finset Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation.Prevalence

/-- Conditional service mass for a specified sequence of potential
receipts. All other randomness and all layout choices are integrated. -/
def mix (q : ℝ) (f : List Bool → ℝ) : ℕ → ℝ
  | 0 => f []
  | n+1 => (1-q)*mix q (fun l => f (false::l)) n + q*mix q (fun l => f (true::l)) n

variable {q t M : ℝ} {f : List Bool → ℝ} {n : ℕ}

theorem mix_bound (hq : q ∈ Icc (0:ℝ) 1) (h : ∀ w : List Bool, w.length = n → f w ∈ Icc (0:ℝ) M) :
    mix q f n ∈ Icc (0:ℝ) M := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    have hb (b : Bool) : mix q (fun l => f (b::l)) n ∈ Icc (0:ℝ) M :=
      ih (fun w hw => h _ (by simp [hw]))
    rw [mix]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (hb _).1) (mul_nonneg hq.1 (hb _).1),
      by linarith [mul_le_mul_of_nonneg_left (hb false).2 (sub_nonneg.mpr hq.2),
        mul_le_mul_of_nonneg_left (hb true).2 hq.1]⟩

theorem mix_difference (hq : q ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hd : q < t)
    (h : ∀ w : List Bool, w.length = n → f w ∈ Icc (0:ℝ) M) :
    |mix t f n - mix q f n| ≤ (t-q)*(n*M) := by
  induction n generalizing f with
  | zero => simp [mix]
  | succ n ih =>
    have hh (b : Bool) (w : List Bool) (hw : w.length = n) :
        f (b::w) ∈ Icc (0:ℝ) M := h _ (by simp [hw])
    have hb (b : Bool) := mix_bound (f := fun l => f (b::l)) hq (hh b)
    have hi (b : Bool) := abs_le.mp (ih (f := fun l => f (b::l)) (hh b))
    rw [mix,mix,abs_le,Nat.cast_succ]
    have h1 := sub_nonneg.mpr ht.2
    have h2 := sub_nonneg.mpr hd.le
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hi false).1 h1,
        mul_le_mul_of_nonneg_left (hi true).1 ht.1,
        mul_le_mul_of_nonneg_left (hb false).2 h2,mul_nonneg h2 (hb true).1]
    linarith [mul_le_mul_of_nonneg_left (hi false).2 h1,
      mul_le_mul_of_nonneg_left (hi true).2 ht.1,
      mul_le_mul_of_nonneg_left (hb true).2 h2,mul_nonneg h2 (hb false).1]

def duration (q : ℝ) (f : List Bool → ℝ) := ∑' n, mix q f n

theorem variation {z C : ℝ} (hz : z ∈ Ico (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hd : q < t)
    (h : ∀ w : List Bool, f w ∈ Icc (0:ℝ) (C*z^w.length)) :
    |duration t f - duration q f| ≤ (t-q)*C*(z/(1-z)^2) := by
  have hh (n : ℕ) (w : List Bool) (hw : w.length = n) :
      f w ∈ Icc (0:ℝ) (C*z^n) := by simpa [hw] using h w
  have ha (a : ℝ) (h' : a ∈ Icc (0:ℝ) 1) : Summable (mix a f) :=
    Summable.of_nonneg_of_le (fun n => (mix_bound h' (hh n)).1)
      (fun n => (mix_bound h' (hh n)).2) ((summable_geometric_of_lt_one hz.1 hz.2).mul_left C)
  have he := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := z) (by rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2)).mul_left ((t-q)*C)
  rw [duration,duration,← (ha t ht).tsum_sub (ha q hq),← he.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ((ha t ht).sub (ha q hq)).norm).trans
    (Summable.tsum_le_tsum ?_ ((ha t ht).sub (ha q hq)).norm he.summable)
  intro n
  rw [Real.norm_eq_abs]
  exact (mix_difference hq ht hd (hh n)).trans_eq (by ring)

end RenewableSelfRevision.Formation.Prevalence
