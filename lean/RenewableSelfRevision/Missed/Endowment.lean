import RenewableSelfRevision.Missed.Regimes

/-! A changed action can bypass a positive-mean obstruction if its
external endowment grows with capacity. Each operation still costs one. -/
noncomputable section
namespace RenewableSelfRevision.Missed.Endowment
open Real Filter Topology Perron.Block
variable {B x : ℕ}

def fills (B : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | 0,n+1 => 1 + fills B (B-1) n
  | x+1,n+1 => fills B x n

def left (B : ℕ) : ℕ → ℕ → ℕ
  | x,0 => x
  | 0,n+1 => left B (B-1) n
  | x+1,n+1 => left B x n

def success (B : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | _,0 => 1
  | 0,n+1 => p * success B p (B-1) n
  | x+1,n+1 => success B p x n

theorem balance (hB : 0 < B) (hx : x ≤ B) (n : ℕ) :
    left B x n ≤ B ∧ n + left B x n = x + B * fills B x n := by
  induction n generalizing x with
  | zero => simp [left,fills,hx]
  | succ n ih =>
    cases x with
    | zero =>
      obtain ⟨h,h'⟩ := ih (x:=B-1) (by omega)
      rw [left,fills,mul_add,mul_one]
      exact ⟨h,by omega⟩
    | succ x =>
      obtain ⟨h,h'⟩ := ih (x:=x) (by omega)
      rw [left,fills]
      exact ⟨h,by omega⟩

theorem product (p : ℝ) (n : ℕ) : success B p x n = p ^ fills B x n := by
  induction n generalizing x with
  | zero => simp [success,fills]
  | succ n ih => cases x <;> simp only [success,ih,fills,pow_add,pow_one]

theorem rate (hB : 0 < B) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    factor (success B p B) = exp (log p / B) := by
  let r := exp (log p / B)
  have he (n : ℕ) : 1*r^n ≤ success B p B n ∧ success B p B n ≤ p⁻¹*r^n := by
    obtain ⟨hl,hh⟩ := balance hB le_rfl n
    have h1 : (B:ℝ)*fills B B n ≤ n := by exact_mod_cast (show B*fills B B n ≤ n by omega)
    have h2 : (n:ℝ) ≤ B + B*fills B B n := by exact_mod_cast
      (show n ≤ B+B*fills B B n by omega)
    have h3 := log_nonpos hp.le hp'
    have h4 : 0 < (B:ℝ) := by positivity
    have hpw (k : ℕ) : p^k = exp (k*log p) := by rw [Real.exp_nat_mul,exp_log hp]
    have hi : p⁻¹ = exp (-(log p)) := by rw [exp_neg,exp_log hp]
    unfold r
    rw [one_mul,product,hpw,hi,← Real.exp_nat_mul,← exp_add,exp_le_exp,exp_le_exp]
    constructor
    · field_simp
      nlinarith only [mul_le_mul_of_nonpos_right h1 h3]
    · field_simp
      nlinarith only [mul_le_mul_of_nonpos_right h2 h3]
  exact le_antisymm ((factor_bounds one_pos (inv_pos.mpr hp) (exp_pos _).le (exp_pos _).le he).2)
    ((factor_bounds one_pos (inv_pos.mpr hp) (exp_pos _).le (exp_pos _).le he).1)

theorem half :
    Tendsto (fun B : ℕ => factor (success B (1/2) B)) atTop (𝓝 1) := by
  have ht := (tendsto_natCast_atTop_atTop.const_div_atTop (log (1/2))).rexp
  rw [exp_zero] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun _ hb => (rate hb (by norm_num) (by norm_num)).symm)

theorem free (hB : 0 < B) : factor (success B 1 B) = 1 := by
  simp [rate hB one_pos le_rfl]

end RenewableSelfRevision.Missed.Endowment
