import RenewableSelfRevision.Duration.Basic

/-! Explicit survival with a separate risk of failure. No independence
is needed. The state X may encode the entire history and remaining stock. -/
noncomputable section
namespace RenewableSelfRevision.Duration
open Filter Topology Finset
variable {X A : Type*} [Fintype A] {η : ℝ} {h : ℝ → ℕ}

theorem conditional_failure (hη : η ≤ 1) {P : ℕ → ℝ} (hz : P 0 ≤ 1)
    (hs : ∀ n : ℕ, P (n+1) ≤ (1-η)*P n) (n : ℕ) :
    P n ≤ (1-η)^n := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ']
    exact (hs n).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hη))

theorem failure_limit (hη : 0 < η) (hη' : η ≤ 1)
    (hh : Tendsto h atTop atTop) {P : ℝ → X → ℕ → ℝ}
    (hz : ∀ B x, P B x 0 ≤ 1)
    (hs : ∀ B x n, P B x (n+1) ≤ (1-η)*P B x n)
    (θ : ℝ) (hθ : 0 < θ) : ∀ᶠ B in atTop, ∀ x, P B x (h B) < θ := by
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hη') (sub_lt_self _ hη)).comp hh
  filter_upwards [he.eventually_lt_const hθ] with B heB x
  exact (conditional_failure hη' (hz B x) (hs B x) _).trans_lt heB

/-- Only probabilities of continuing actions enter the sum. -/
def step (q : X → A → ℝ) (next : X → A → X) (f : X → ℝ) (x : X) :=
  ∑ a, q x a * f (next x a)

def retained (q : X → A → ℝ) (next : X → A → X) (x : X) (n : ℕ) :=
  (step q next)^[n] (fun _ => 1) x

variable (q : X → A → ℝ) (next : X → A → X)

theorem retained_succ (x : X) (n : ℕ) :
    retained q next x (n+1) = ∑ a, q x a * retained q next (next x a) n := by
  rw [retained,Function.iterate_succ_apply']
  rfl

theorem retained_nonneg (hn : ∀ x a, 0 ≤ q x a) (x : X) (n : ℕ) :
    0 ≤ retained q next x n := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [retained_succ]
    exact sum_nonneg fun a _ => mul_nonneg (hn _ _) (ih _)

theorem retained_step (hn : ∀ x a, 0 ≤ q x a) (hf : ∀ x, ∑ a, q x a ≤ 1-η)
    (x : X) (n : ℕ) : retained q next x (n+1) ≤ (1-η)*retained q next x n := by
  induction n generalizing x with
  | zero => simpa [retained_succ,show ∀ x, retained q next x 0 = 1 from fun _ => rfl] using hf x
  | succ n ih =>
    rw [retained_succ,retained_succ q next x n,mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_left_comm (1-η)]
    exact mul_le_mul_of_nonneg_left (ih _) (hn _ _)

theorem retained_bound (hη : η ≤ 1) (hn : ∀ x a, 0 ≤ q x a)
    (hf : ∀ x, ∑ a, q x a ≤ 1-η) (x : X) (n : ℕ) :
    retained q next x n ≤ (1-η)^n :=
  conditional_failure hη le_rfl (retained_step q next hn hf x) n

theorem retained_limit (hη : 0 < η) (hη' : η ≤ 1)
    (hh : Tendsto h atTop atTop) (q : ℝ → X → A → ℝ) (next : ℝ → X → A → X)
    (hn : ∀ B x a, 0 ≤ q B x a) (hf : ∀ B x, ∑ a, q B x a ≤ 1-η)
    (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ B in atTop, ∀ x, retained (q B) (next B) x (h B) < θ :=
  failure_limit hη hη' hh (P:=fun B => retained (q B) (next B)) (fun _ _ => le_rfl)
    (fun B => retained_step _ _ (hn B) (hf B)) θ hθ

end RenewableSelfRevision.Duration
