import RenewableSelfRevision.HistoricalBasal.Hereditary

/-!
The four transient states of the parent in the hereditary separation theorem.
The death and hostile-entry rates enter only through their sum l. A bud pays
one charge and always leaves the parent uncharged, including on a mutation.
Only the faithful daughter contributes to the immediate reward.
-/
noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Repaired
open Filter Topology

inductive State where
  | intact | charged | damaged | damagedCharged
open State

/-- Expected one-jump reward plus the continuation value.
A fatal exit contributes zero. The continuation is for this parent only. -/
def step (q u r d l b : ℝ) (v : State → ℝ) : State → ℝ
  | intact => (u*v charged + d*v damaged)/(u+d+l)
  | charged => (b*(q+v intact) + d*v damagedCharged)/(b+d+l)
  | damaged => (u/(u+l))*v damagedCharged
  | damagedCharged => (r/(r+l))*v intact

def factor (u r d l : ℝ) := u/(u+d+l-d*(u/(u+l))*(r/(r+l)))
def value (q u r d l b : ℝ) :=
  let a := factor u r d l
  a*b*q/(d+l-a*d*(r/(r+l))+(1-a)*b)

variable {q u r d l b c : ℝ}

theorem rates (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d) (hl : 0 < l) :
    u < u+d+l-d*(u/(u+l))*(r/(r+l)) ∧
    factor u r d l ∈ Set.Ioo (0:ℝ) 1 ∧
    0 < d+l-factor u r d l*d*(r/(r+l)) := by
  have hU : u/(u+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hR : r/(r+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hD : u < u+d+l-d*(u/(u+l))*(r/(r+l)) := by
    have H := mul_le_of_le_one_right (show 0 ≤ d*(u/(u+l)) by positivity) hR.le
    linarith [mul_le_of_le_one_right hd hU.le]
  have hA : factor u r d l ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hu (hu.trans hD),(div_lt_one (hu.trans hD)).mpr hD⟩
  refine ⟨hD,hA,?_⟩
  have H := mul_le_of_le_one_right (mul_nonneg hA.1.le hd) hR.le
  linarith [mul_le_of_le_one_left hd hA.2.le]

theorem formula (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d) (hl : 0 < l) (hb : 0 < b)
    {v : State → ℝ} (h : v = step q u r d l b v) :
    v intact = factor u r d l * v charged ∧
    (b+d+l)*v charged = b*(q+v intact)+d*(r/(r+l))*v intact ∧
    v intact = value q u r d l b := by
  obtain ⟨hD,hA,hI⟩ := rates hu hr hd hl
  have hx := congrFun h intact
  have hy := congrFun h charged
  have hz := congrFun h damaged
  have hw := congrFun h damagedCharged
  simp only [step] at hx hy hz hw
  rw [hz,hw,eq_div_iff (by positivity : u+d+l ≠ 0)] at hx
  rw [hw,eq_div_iff (by positivity : b+d+l ≠ 0)] at hy
  have ha : v intact = factor u r d l*v charged := by
    rw [factor,div_mul_eq_mul_div,eq_div_iff (hu.trans hD).ne']
    linear_combination hx
  have h2 : (b+d+l)*v charged = b*(q+v intact)+d*(r/(r+l))*v intact := by
    linear_combination hy
  refine ⟨ha,h2,?_⟩
  have hp := add_pos hI (mul_pos (sub_pos.mpr hA.2) hb)
  unfold value
  dsimp only
  rw [eq_div_iff hp.ne']
  linear_combination (b+d+l)*ha + factor u r d l*h2

theorem ordering (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d) (hl : 0 < l)
    (hq : 0 < q) (hb : 0 < b) (hbc : b < c) :
    value q u r d l b < value q u r d l c := by
  obtain ⟨_,hA,hI⟩ := rates hu hr hd hl
  have hb' := add_pos hI (mul_pos (sub_pos.mpr hA.2) hb)
  have hc' := add_pos hI (mul_pos (sub_pos.mpr hA.2) (hb.trans hbc))
  unfold value
  dsimp only
  rw [div_lt_div_iff₀ hb' hc']
  have hp := mul_pos (mul_pos (mul_pos hA.1 hq) hI) (sub_pos.mpr hbc)
  linear_combination hp

/-- Reward for the first n jumps, including fatal jumps. No infinite
expectation or fixed-point solution is assumed. -/
def limited (q u r d l b : ℝ) : ℕ → State → ℝ
  | 0 => fun _ => 0
  | n+1 => step q u r d l b (limited q u r d l b n)

def total (q u r d l b : ℝ) (s : State) := ⨆ n, limited q u r d l b n s

theorem monotone_step (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hb : 0 < b) :
    Monotone (step q u r d l b) := by
  intro v w h s
  cases s <;> simp only [step]
  · exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (h _) hu.le)
        (mul_le_mul_of_nonneg_left (h _) hd)) (by positivity)
  · exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h _)) hb.le)
        (mul_le_mul_of_nonneg_left (h _) hd)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (h _) (by positivity)

/-- Each charged state can earn at rate at most b*q and the fatal
hazard is l in all four states. This constant also bounds every iterate. -/
theorem iterate (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hb : 0 < b) :
    Monotone (limited q u r d l b) ∧
    ∀ n s, limited q u r d l b n s ≤ b*q/l := by
  have hm := monotone_step (q:=q) hu hr hd hl hb
  let k := b*q/l
  have hk : 0 < k := by unfold k; positivity
  have he : b*q = k*l := (div_mul_cancel₀ _ hl.ne').symm
  have hs : step q u r d l b (fun _ => k) ≤ (fun _ => k) := by
    intro s
    cases s <;> simp only [step]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      linear_combination he
    · exact mul_le_of_le_one_left hk.le ((div_le_one (by positivity)).mpr (by linarith))
    · exact mul_le_of_le_one_left hk.le ((div_le_one (by positivity)).mpr (by linarith))
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero =>
      intro s
      cases s <;> simp only [limited,step] <;> positivity
    | succ n ih => exact hm ih
  · intro n
    induction n with
    | zero => exact fun _ => hk.le
    | succ n ih => exact (hm ih).trans hs

theorem converges (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hb : 0 < b) (s : State) :
    Tendsto (fun n => limited q u r d l b n s) atTop (𝓝 (total q u r d l b s)) := by
  obtain ⟨hm,hk⟩ := iterate hu hr hd hl hq hb
  apply tendsto_atTop_ciSup (fun _ _ h => hm h s)
  exact ⟨b*q/l,fun _ ⟨n,hn⟩ => hn ▸ hk n s⟩

theorem equation (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hb : 0 < b) :
    total q u r d l b = step q u r d l b (total q u r d l b) := by
  have ht := converges hu hr hd hl hq hb
  funext s
  have hs := (ht s).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hs
  change Tendsto (fun n => step q u r d l b (limited q u r d l b n) s) _ _
  cases s with
  | intact => exact (((ht charged).const_mul u).add
      ((ht damaged).const_mul d)).div_const (u+d+l)
  | charged => exact ((((tendsto_const_nhds (x:=q)).add
      (ht intact)).const_mul b).add ((ht damagedCharged).const_mul d)).div_const (b+d+l)
  | damaged => exact (ht damagedCharged).const_mul (u/(u+l))
  | damagedCharged => exact (ht intact).const_mul (r/(r+l))

theorem exact_mean (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hb : 0 < b) :
    total q u r d l b intact = value q u r d l b :=
  (formula hu hr hd hl hb (equation hu hr hd hl hq hb)).2.2

theorem differential (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hb : 0 < b) (hbc : b < c) :
    total q u r d l b intact < total q u r d l c intact := by
  rw [exact_mean hu hr hd hl hq hb,exact_mean hu hr hd hl hq (hb.trans hbc)]
  exact ordering hu hr hd hl hq hb hbc

open MeasureTheory
open scoped ENNReal

/-- Only the indicator of a faithful bud is needed from each jump.
The stream is padded by false after the parent's loss. -/
abbrev Run := ℕ → Bool
def ended : Run := fun _ => false
def prependMark (k : Bool) (x : Run) : Run := fun n => Nat.casesOn n k x
def count : ℕ → Run → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => (if x 0 then 1 else 0)+count n (fun j => x (j+1))

theorem count_meas (n : ℕ) : Measurable (count n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable (fun x : Run => fun j => x (j+1)) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply (j+1))
    have m : Measurable (fun k : Bool => if k then (1:ℝ≥0∞) else 0) :=
      measurable_of_finite _
    exact (m.comp (measurable_pi_apply 0)).add (ih.comp h)

theorem count_mono : Monotone count := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  induction n with
  | zero => exact fun _ => bot_le
  | succ n ih => exact fun x => add_le_add le_rfl (ih (fun j => x (j+1)))

@[simp] theorem count_ended (n : ℕ) : count n ended = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (zero_add _).trans ih

def after (μ : State → Measure Run) (f : Run → ℝ≥0∞) (k : Bool) (s : State) :=
  ∫⁻ x, f (prependMark k x) ∂μ s

theorem after_false (μ : State → Measure Run) (n : ℕ) (s : State) :
    after μ (count (n+1)) false s = ∫⁻ x, count n x ∂μ s := by
  unfold after
  apply lintegral_congr
  intro x
  exact zero_add _

theorem after_true (μ : State → Measure Run) (n : ℕ) (s : State) (hs : IsProbabilityMeasure (μ s)) :
    after μ (count (n+1)) true s = 1 + ∫⁻ x, count n x ∂μ s := by
  change (∫⁻ x, 1 + count n x ∂μ s) = _
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]

/-- First-event decomposition of the four stream laws. The interface
contains no assertion about truncations, means, or limits. -/
structure Race (q u r d l b : ℝ) (μ : State → Measure Run) : Prop where
  prob : ∀ s, IsProbabilityMeasure (μ s)
  uncharged : ∀ f : Run → ℝ≥0∞, Measurable f →
    (∫⁻ x, f x ∂μ intact) =
      ENNReal.ofReal (u/(u+d+l))*after μ f false charged +
      ENNReal.ofReal (d/(u+d+l))*after μ f false damaged +
      ENNReal.ofReal (l/(u+d+l))*f ended
  full : ∀ f : Run → ℝ≥0∞, Measurable f →
    (∫⁻ x, f x ∂μ charged) =
      ENNReal.ofReal (b*q/(b+d+l))*after μ f true intact +
      ENNReal.ofReal (b*(1-q)/(b+d+l))*after μ f false intact +
      ENNReal.ofReal (d/(b+d+l))*after μ f false damagedCharged +
      ENNReal.ofReal (l/(b+d+l))*f ended
  damagedEmpty : ∀ f : Run → ℝ≥0∞, Measurable f →
    (∫⁻ x, f x ∂μ damaged) = ENNReal.ofReal (u/(u+l))*after μ f false damagedCharged +
      ENNReal.ofReal (l/(u+l))*f ended
  damagedFull : ∀ f : Run → ℝ≥0∞, Measurable f →
    (∫⁻ x, f x ∂μ damagedCharged) = ENNReal.ofReal (r/(r+l))*after μ f false intact +
      ENNReal.ofReal (l/(r+l))*f ended

variable {μ ν : State → Measure Run}

theorem finite_expectation (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hq1 : q ≤ 1) (hb : 0 < b) (h : Race q u r d l b μ)
    (n : ℕ) (s : State) :
    (∫⁻ x, count n x ∂μ s) = ENNReal.ofReal (limited q u r d l b n s) := by
  induction n generalizing s with
  | zero => simp [count,limited]
  | succ n ih =>
    have hv (s : State) : 0 ≤ limited q u r d l b n s :=
      (iterate hu hr hd hl hq hb).1 (Nat.zero_le n) s
    have hu' := sub_nonneg.mpr hq1
    have hi := count_meas (n+1)
    have h₁ := hv intact
    have h₂ := hv charged
    have h₃ := hv damaged
    have h₄ := hv damagedCharged
    cases s with
    | intact =>
      rw [h.uncharged _ hi,count_ended,mul_zero,add_zero,after_false,after_false,ih,ih]
      simp only [limited,step]
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    | charged =>
      rw [h.full _ hi,count_ended,mul_zero,add_zero,after_false,after_false,
          after_true _ _ _ (h.prob _),ih,ih]
      simp only [limited,step]
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one h₁,
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    | damaged =>
      rw [h.damagedEmpty _ hi,count_ended,mul_zero,add_zero,after_false,ih]
      exact (ENNReal.ofReal_mul (by positivity : 0 ≤ u/(u+l))).symm
    | damagedCharged =>
      rw [h.damagedFull _ hi,count_ended,mul_zero,add_zero,after_false,ih]
      exact (ENNReal.ofReal_mul (by positivity : 0 ≤ r/(r+l))).symm

def offspring (x : Run) := ⨆ n, count n x
def expectation (μ : State → Measure Run) := ∫⁻ x, offspring x ∂μ intact

theorem repaired_mean (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hq1 : q ≤ 1) (hb : 0 < b) (h : Race q u r d l b μ) :
    expectation μ = ENNReal.ofReal (value q u r d l b) := by
  unfold expectation offspring
  rw [lintegral_iSup count_meas count_mono]
  simp_rw [finite_expectation hu hr hd hl hq hq1 hb h]
  have hm := (iterate hu hr hd hl hq hb).1
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp (converges hu hr hd hl hq hb intact)
  rw [exact_mean hu hr hd hl hq hb] at ht
  exact tendsto_nhds_unique
    (tendsto_atTop_iSup (fun _ _ hle => ENNReal.ofReal_mono (hm hle intact))) ht

theorem repaired_strict (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hq1 : q ≤ 1) (hb : 0 < b) (hbc : b < c)
    (h : Race q u r d l b μ) (k : Race q u r d l c ν) :
    expectation μ < expectation ν ∧ expectation ν ≠ ⊤ := by
  rw [repaired_mean hu hr hd hl hq hq1 hb h,
    repaired_mean hu hr hd hl hq hq1 (hb.trans hbc) k]
  have hc := hb.trans hbc
  obtain ⟨_,hA,hI⟩ := rates hu hr hd hl
  have hv : 0 < value q u r d l c :=
    div_pos (mul_pos (mul_pos hA.1 hc) hq) (add_pos hI (mul_pos (sub_pos.mpr hA.2) hc))
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff hv).mpr (ordering hu hr hd hl hq hb hbc),
    ENNReal.ofReal_ne_top⟩

/-- The conservative calculation from the earlier module kills the parent
at its first damage. Its faithful mean remains a lower bound with repair. -/
theorem conservative (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hb : 0 < b) :
    Hereditary.mean q u b (d+l) ≤ value q u r d l b := by
  obtain ⟨hD,hA,hI⟩ := rates hu hr hd hl
  have ha := hA.1
  have he : u ≤ factor u r d l * (u+(d+l)) := by
    calc
      _ = factor u r d l * (u+d+l-d*(u/(u+l))*(r/(r+l))) :=
        (div_mul_cancel₀ _ (hu.trans hD).ne').symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        rw [← add_assoc]
        exact sub_le_self _ (by positivity)
  have hc := add_pos hI (mul_pos (sub_pos.mpr hA.2) hb)
  unfold Hereditary.mean value
  dsimp only
  rw [div_le_div_iff₀ (by positivity) hc]
  have h₁ := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ q*b*((d+l)+b))
  have h₂ : 0 ≤ q*b*factor u r d l*u*d*(r/(r+l)) := by positivity
  linear_combination h₁ + h₂

theorem lower (hu : 0 < u) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) (hq : 0 < q) (hq1 : q ≤ 1) (hb : 0 < b) (h : Race q u r d l b μ) :
    ENNReal.ofReal (Hereditary.mean q u b (d+l)) ≤ expectation μ := by
  rw [repaired_mean hu hr hd hl hq hq1 hb h]
  exact ENNReal.ofReal_mono (conservative hu hr hd hl hq hb)

end RenewableSelfRevision.HistoricalBasal.Repaired
