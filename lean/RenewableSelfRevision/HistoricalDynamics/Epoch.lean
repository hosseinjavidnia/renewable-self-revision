import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics

/-- A signed drift obstruction. No assumption of exact increments. -/
theorem driftBound {x : ℕ → ℝ} {a : ℝ} (h : ∀ n, x (n+1) ≤ x n + a) (n : ℕ) :
    x n ≤ x 0 + n*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [h n]

theorem driftNeeded {x : ℕ → ℝ} {a : ℝ} (h : ∀ n, x (n+1) ≤ x n + a)
    (hx : ∀ n, 0 ≤ x n) : 0 ≤ a := by
  by_contra! hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (x 0 / -a)
  rw [div_lt_iff₀ (neg_pos.mpr hneg)] at hn
  linarith [driftBound h n, hx n]

theorem preload {x : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ n, x (n+1) ≤ x n - r) {n : ℕ} (hx : 0 ≤ x n) : (n : ℝ) ≤ x 0 / r := by
  apply (le_div_iff₀ hr).2
  have d := driftBound (x := x) (a := -r) (by intro j; linarith [h j]) n
  linarith

def fill (cap net start : ℝ) : ℕ → ℝ
  | 0 => start
  | n+1 => min cap (fill cap net start n + net)

theorem fillUpper (cap net start : ℝ) (n : ℕ) :
    fill cap net start n ≤ start + n * net :=
  driftBound (x := fill cap net start) (fun _ => min_le_right _ _) n

theorem fillExact {cap net start : ℝ} (hb : start ≤ cap) (ha : 0 ≤ net) (n : ℕ) :
    fill cap net start n = min cap (start + n * net) := by
  induction n with
  | zero => simp [fill, min_eq_right hb]
  | succ n ih =>
    rw [fill, ih, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    rcases le_total cap (start + ↑n * net) with hl | hl
    · rw [min_eq_left hl, min_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [min_eq_right hl]

theorem fillGuard {cap net start : ℝ} (hb : start ≤ cap) (ha : 0 ≤ net) (n : ℕ) :
    start ≤ fill cap net start n := by
  rw [fillExact hb ha]
  exact le_min hb (le_add_of_nonneg_right (by positivity))

/-- The state for a maintenance coordinate is the pre-insult quantity.
For a work or switching coordinate it is the stock before the switch.
Charge the insult/switch, then process H capped gains. -/
def stock (cap net : ℝ) (H : ℕ) (debit : ℕ → ℝ) : ℕ → ℝ
  | 0 => cap
  | n+1 => fill cap net (stock cap net H debit n - debit n) H

theorem epochFull {cap net toll : ℝ} {H : ℕ} (ha : 0 ≤ net) (hr : toll ≤ H * net)
    {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n ∧ d n ≤ toll) (n : ℕ) :
    stock cap net H d n = cap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hp, ht⟩ := hd n
    rw [stock, ih, fillExact (by linarith) ha, min_eq_left (by linarith)]

def universal (cap net toll : ℝ) (H : ℕ) (guard : ℝ → Prop) : Prop :=
  ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n ∧ d n ≤ toll) → ∀ n i, i < H →
    guard (fill cap net (stock cap net H d n - d n) i)

/-- Both a strict work/maintenance floor and a weak component floor are
allowed. Worst-case debit is attained by alternating regimes. -/
theorem regularThreshold {cap net toll : ℝ} {H : ℕ} (hH : 0 < H) (ht : 0 ≤ toll)
    {guard : ℝ → Prop} (mono : ∀ x y, x ≤ y → guard x → guard y)
    (floor : ∀ x, guard x → 0 ≤ x) :
    universal cap net toll H guard ↔ guard (cap - toll) ∧ toll ≤ H * net := by
  constructor
  · intro h
    let x := stock cap net H (fun _ => toll)
    have hg : ∀ n, guard (x n - toll) := fun n =>
      h _ (fun _ => ⟨ht, le_rfl⟩) n 0 hH
    refine ⟨hg 0, ?_⟩
    have d : ∀ n, x (n+1) ≤ x n + ((H : ℝ) * net - toll) := by
      intro n
      change fill cap net (x n - toll) H ≤ _
      linarith [fillUpper cap net (x n - toll) H]
    have hn := driftNeeded d (fun n => by linarith [floor _ (hg n)])
    linarith
  · rintro ⟨hg, hr⟩ d hd n i _
    have ha : 0 ≤ net := nonneg_of_mul_nonneg_right (ht.trans hr) (by exact_mod_cast hH)
    rw [epochFull ha hr hd]
    refine mono _ _ ?_ hg
    obtain ⟨hp, hw⟩ := hd n
    exact (sub_le_sub_left hw _).trans (fillGuard (by linarith) ha i)

/-- A finite lag below capacity cannot improve if worst-case demand
outstrips the permitted input. Upper bounds alone provide this direction. -/
theorem underdelivery : ¬universal 5 0 1 4 (fun w => 0 ≤ w) ∧
    universal 5 1 1 4 (fun w => 0 ≤ w) := by
  constructor
  · rw [regularThreshold (by decide) (by norm_num)
      (fun _ _ h h' => h'.trans h) (fun _ h => h)]
    norm_num
  · rw [regularThreshold (by decide) (by norm_num)
      (fun _ _ h h' => h'.trans h) (fun _ h => h)]
    norm_num

end RenewableSelfRevision.HistoricalDynamics
