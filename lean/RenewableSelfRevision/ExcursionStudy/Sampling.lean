import RenewableSelfRevision.TriangleAudit.Ledger

/-! Full support and original physical measurement under adaptive changes of law. -/
noncomputable section
namespace RenewableSelfRevision.ExcursionStudy
open Triangle Finset
open scoped Classical

structure Offers where
  row : List Act → Act → ℝ
  pos : ∀ h a, 0 < row h a
  total : ∀ h, ∑ a ∈ alphabet, row h a = 1

/-- History is most recent first. After failure the rows can be arbitrary
positive probability vectors, since the physical event then has value zero. -/
def path (p : Offers) (h : List Act) : List Act → ℝ
  | [] => 1
  | a::w => p.row h a * path p (a::h) w

theorem support (p : Offers) (h w : List Act) : 0 < path p h w := by
  induction w generalizing h with
  | nil => simp [path]
  | cons a w ih => exact mul_pos (p.pos h a) (ih _)

theorem normalized (p : Offers) (h : List Act) (t : ℕ) :
    ∑ w ∈ words t, path p h w = 1 := by
  induction t generalizing h with
  | zero => simp [words,path]
  | succ t ih =>
    rw [words,sum_image prepend_injective.injOn,sum_product]
    simp only [prepend,path,←mul_sum,ih,mul_one,p.total]

/-- The window, survival and switches are those of the physical model.
No reset, spill exclusion or change to the terminal predicate is used. -/
theorem inverse (p : Offers) (b : ℕ) (d : Bool) (ε : ℝ) (t : ℕ) :
    ∑ w ∈ words t, path p [] w *
      (if w ∈ measured b d ε t then 1 / (4^t * path p [] w) else 0)
    = mass (measured b d ε t) t := by
  have sub : measured b d ε t ⊆ words t :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hw (w : List Act) : path p [] w *
      (if w ∈ measured b d ε t then 1 / (4^t * path p [] w) else 0)
    = if w ∈ measured b d ε t then (1:ℝ) / 4^t else 0 := by
    split_ifs
    · have hp := support p [] w
      field_simp
    · simp
  simp_rw [hw]
  rw [←sum_filter,show (words t).filter (· ∈ measured b d ε t) = measured b d ε t by
    ext w
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => sub h]
  simp [mass,div_eq_mul_inv]

def past : List Act → State
  | [] => full
  | a::h => step (past h) a

/-- Under a one-sided component test the product inequality propagates
even when the offer rows depend on full prehistories. -/
theorem upperProduct {b : ℕ} (p : Offers) {v : State → ℝ} {u q : ℝ}
    (hu : 0 ≤ u) (hq : 0 ≤ q)
    (test : ∀ h s a, s = past h → Valid b s → Valid b (step s a) →
       v (step s a) ≤ 4 * u * p.row h a * q ^ spill s a * v s)
    (h : List Act) {s : State} (prior : s = past h) {w : List Act} (ok : survives b s w) :
    v (finish s w) ≤ (4*u)^w.length * path p h w * q ^ lost s w * v s := by
  induction w generalizing h s with
  | nil => simp [path,finish,lost]
  | cons a w ih =>
    have h₁ := test h s a prior ok.1 (start_valid ok.2)
    have h₂ := ih (a::h) (show step s a = past (a::h) by rw [prior,past]) ok.2
    rw [finish,List.length_cons,path,lost,pow_succ,pow_add]
    refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ ?_).trans_eq ?_)
    · have := support p (a::h) w
      positivity
    · ring

theorem lowerProduct {b : ℕ} (p : Offers) {v : State → ℝ} {l q : ℝ}
    (hl : 0 ≤ l) (hq : 0 ≤ q)
    (test : ∀ h s a, s = past h → Valid b s → Valid b (step s a) →
       4 * l * p.row h a * q ^ spill s a * v s ≤ v (step s a))
    (h : List Act) {s : State} (prior : s = past h) {w : List Act} (ok : survives b s w) :
    (4*l)^w.length * path p h w * q ^ lost s w * v s ≤ v (finish s w) := by
  induction w generalizing h s with
  | nil => simp [path,finish,lost]
  | cons a w ih =>
    have h₁ := test h s a prior ok.1 (start_valid ok.2)
    have h₂ := ih (a::h) (show step s a = past (a::h) by rw [prior,past]) ok.2
    rw [finish,List.length_cons,path,lost,pow_succ,pow_add]
    refine le_trans ?_ h₂
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ ?_)
    · exact le_of_eq (by ring)
    · have := support p (a::h) w
      positivity

/-- Nonnegative estimators may be rounded down or otherwise dominated
pointwise. No independence is needed for this one-sided confidence bound. -/
theorem confidence {Ω : Type*} (runs : Finset Ω) (prob statistic : Ω → ℝ)
    (hp : ∀ i, 0 ≤ prob i) (hs : ∀ i, 0 ≤ statistic i)
    {value α : ℝ} (ha : 0 < α) (hv : 0 < value)
    (hm : ∑ i ∈ runs, prob i * statistic i ≤ value) :
    ∑ i ∈ runs.filter (fun i => value < α * statistic i), prob i ≤ α := by
  let R := runs.filter (fun i => value < α * statistic i)
  apply le_of_mul_le_mul_right _ hv
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ R, prob i * (α * statistic i) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.le (hp _)
    _ = α * ∑ i ∈ R, prob i * statistic i := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ α * value := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
        mul_nonneg (hp i) (hs i)).trans hm) ha.le

/-- Sufficient and necessary spill bounds are different. -/
theorem inside {b m : ℕ} {w : List Act} (ok : survives b full w)
    (hb : b ≤ m) (hm : lost full w ≤ m) : |sumH false w| ≤ (m : ℤ) := by
  have t := terminal_valid ok
  have hz : total full = 0 := by rfl
  rw [signed_balance full w,hz,abs_le]
  unfold Valid at t
  unfold total
  omega

/-- A one-sided deterministic cap, valid for either mark. The bound C
can include the maximum permitted spill factor and the terminal potential. -/
theorem massUpper (p : Offers) {t : ℕ} {A : Finset (List Act)} (sub : A ⊆ words t)
    {C : ℝ} (hc : 0 ≤ C) (bd : ∀ w ∈ A, (1:ℝ) / 4^t ≤ C * path p [] w) :
    mass A t ≤ C := by
  have h : mass A t = ∑ _w ∈ A, (1:ℝ) / 4^t := by simp [mass,div_eq_mul_inv]
  rw [h]
  refine (sum_le_sum bd).trans ?_
  rw [←mul_sum]
  have lt : ∑ w ∈ A, path p [] w ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg sub fun w _ _ => (support p [] w).le).trans_eq
      (normalized p [] t)
  exact (mul_le_mul_of_nonneg_left lt hc).trans_eq (mul_one C)

/-- A certified lower likelihood Y, including zero on unsuccessful paths,
has mean at most the original mass. -/
theorem massLower (p : Offers) {t : ℕ} {A : Finset (List Act)} (sub : A ⊆ words t)
    (Y : List Act → ℝ)
    (zero : ∀ w ∈ words t, w ∉ A → Y w = 0)
    (bd : ∀ w ∈ A, path p [] w * Y w ≤ (1:ℝ) / 4^t) :
    ∑ w ∈ words t, path p [] w * Y w ≤ mass A t := by
  rw [← sum_subset sub (fun w h hw => show path p [] w * Y w = 0 by rw [zero w h hw,mul_zero])]
  exact (sum_le_sum bd).trans_eq (by simp [mass,div_eq_mul_inv])

/-- The expected mean is bounded for any joint design whose individual
expectations are bounded. The common upper bound need not be attained. -/
theorem mean {Ω : Type*} (runs : Finset Ω) (prob : Ω → ℝ)
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    {P : ℝ} (bound : ∀ j, ∑ i ∈ runs, prob i * X j i ≤ P) :
    ∑ i ∈ runs, prob i * ((∑ j, X j i) / n) ≤ P := by
  simp_rw [←mul_div_assoc,mul_sum]
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,sum_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => bound j)

/-- Failure at every step of the fixed independent repetition test.
No independence across windows is involved. -/
theorem misses (p : ℝ) (hp : 1/2 ≤ p) (h1 : p ≤ 1) :
    (1-p)^16 ≤ (1:ℝ)/65536 := by
  have := pow_le_pow_left₀ (sub_nonneg.mpr h1)
    (show 1-p ≤ 1/(2:ℝ) by linarith) 16
  norm_num at this ⊢
  exact this

end RenewableSelfRevision.ExcursionStudy
