import RenewableSelfRevision.Airy.Tail

/-! Common-denominator exact integer evaluation of a truncated series
and the next term. Each new denominator incorporates one ratio step. -/
noncomputable section
namespace RenewableSelfRevision.Airy

structure Table where
  total : ℤ
  last : ℤ
  den : ℤ

def factor (k : ℕ) (b : ℤ) (n : ℕ) : ℤ := b^3*(3*n+k+2)*(3*n+k+3)

def table (k : ℕ) (a b : ℤ) : ℕ → Table
  | 0 => ⟨0,a^k,b^k⟩
  | n+1 =>
    let t := table k a b n
    let m := factor k b n
    ⟨(t.total+t.last)*m,t.last*a^3,t.den*m⟩

theorem factor_pos (k : ℕ) {b : ℤ} (hb : 0 < b) (n : ℕ) :
    0 < (factor k b n:ℝ) := by
  unfold factor
  positivity

theorem table_pos (k : ℕ) (a : ℤ) {b : ℤ} (hb : 0 < b) (n : ℕ) :
    0 < ((table k a b n).den:ℝ) := by
  induction n with
  | zero => simp only [table]; positivity
  | succ n ih =>
    simp only [table,Int.cast_mul]
    exact mul_pos ih (factor_pos _ hb _)

theorem table_last (k : ℕ) (a : ℤ) {b : ℤ} (hb : 0 < b) (n : ℕ) :
    term k (a/b) n = (table k a b n).last / ((table k a b n).den:ℝ) := by
  induction n with
  | zero => simp [term,coef,table,div_pow]
  | succ n ih =>
    rw [term_next,ih]
    simp only [table,factor]
    push_cast
    have := table_pos k a hb n
    field_simp

theorem table_sum (k : ℕ) (a : ℤ) {b : ℤ} (hb : 0 < b) (n : ℕ) :
    ∑ i ∈ Finset.range n, term k (a/b) i =
      (table k a b n).total / ((table k a b n).den:ℝ) := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,table_last k a hb]
    have := factor_pos k hb n
    have := table_pos k a hb n
    simp only [table,Int.cast_mul,Int.cast_add]
    field_simp

def Check (k : ℕ) (a b : ℤ) (n : ℕ) (l u d : ℤ) : Prop :=
  let t := table k a b n
  l*t.den < d*(t.total-2*|t.last|) ∧ d*(t.total+2*|t.last|) < u*t.den

instance (k : ℕ) (a b : ℤ) (n : ℕ) (l u d : ℤ) : Decidable (Check k a b n l u d) := by
  unfold Check
  infer_instance

theorem checked (k : ℕ) (a b : ℤ) (n : ℕ) (l u d : ℤ)
    (hb : 0 < b) (hd : 0 < d)
    (hr : 2*|(a:ℝ)/b|^3 ≤ (3*(n:ℝ)+k+2)*(3*n+k+3))
    (h : Check k a b n l u d) :
    (l:ℝ)/d < curve k (a/b) ∧ curve k (a/b) < (u:ℝ)/d := by
  let t := table k a b n
  have hp : 0 < (t.den:ℝ) := table_pos _ _ hb _
  have hp' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h1 : (l:ℝ)*t.den < d*((t.total:ℝ)-2*|(t.last:ℝ)|) := by exact_mod_cast h.1
  have h2 : (d:ℝ)*((t.total:ℝ)+2*|(t.last:ℝ)|) < u*t.den := by exact_mod_cast h.2
  have he := remainder k n ((a:ℝ)/b) hr
  rw [table_sum k a hb,table_last k a hb,abs_div,abs_of_pos hp,abs_le] at he
  change - (2*(|(t.last:ℝ)| / t.den)) ≤ curve k (a/b) - (t.total:ℝ)/t.den ∧
    curve k (a/b) - (t.total:ℝ)/t.den ≤ 2*(|(t.last:ℝ)| / t.den) at he
  field_simp at he
  constructor
  · rw [div_lt_iff₀ hp']
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [mul_le_mul_of_nonneg_left he.1 hp'.le]
  · rw [lt_div_iff₀ hp']
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [mul_le_mul_of_nonneg_left he.2 hp'.le]

end RenewableSelfRevision.Airy
