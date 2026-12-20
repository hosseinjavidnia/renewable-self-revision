import RenewableSelfRevision.HistoricalFormation.Ratio

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation.Floquet
open Filter Real Topology Finset

variable {a b d u v : ℕ → ℝ} {M A B r t : ℝ}

def component (r t : ℝ) (a b : ℕ → ℝ) (n : ℕ) := r^n*a n+t^n*b n

def denominator (r t A B : ℝ) (u v : ℕ → ℝ) (n : ℕ) :=
  1 + A*(∑ j ∈ range n, r^j) + B*(∑ j ∈ range n, t^j) + component r t u v n

theorem extinct (hr : r ∈ Set.Ico (0:ℝ) 1) (ht : t ∈ Set.Ico (0:ℝ) 1)
    (ha : ∀ n, |a n| ≤ M) (hb : ∀ n, |b n| ≤ M) (hd : ∀ n, 1 ≤ d n) :
    Tendsto (fun n => component r t a b n / d n) atTop (𝓝 0) := by
  apply divide _ zero_lt_one (Eventually.of_forall hd)
  simpa [component] using (vanish (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2)
    (Eventually.of_forall ha)).add (vanish (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1 ht.2)
    (Eventually.of_forall hb))

theorem criticalZero (ht : t ∈ Set.Ico (0:ℝ) 1)
    (ha : ∀ n, |a n| ≤ M) (hb : ∀ n, |b n| ≤ M)
    (hA : 0 < A) (hD : ∀ n, 1+A*n+B*(∑ j ∈ range n, t^j) ≤ d n) :
    Tendsto (fun n => component 1 t a b n / d n) atTop (𝓝 0) := by
  have hh : Tendsto d atTop atTop := by
    have hu := (hasSum_geometric_of_lt_one ht.1 ht.2).tendsto_sum_nat.const_mul B
    exact tendsto_atTop_mono hD
      (((tendsto_const_nhds (x:=(1:ℝ))).add_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop hA)).atTop_add hu)
  have hc : ∀ n, |component 1 t a b n| ≤ M+M := by
    intro n
    rw [component,one_pow,one_mul]
    refine (abs_add_le ..).trans (add_le_add (ha n) ?_)
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2.le)).trans (hb n)
  exact (vanish hh.inv_tendsto_atTop (Eventually.of_forall hc)).congr (by
    intro n
    rw [Pi.inv_apply,div_eq_mul_inv,mul_comm])

theorem scaled (hr : 1 < r) (ht : 0 ≤ t) (h : t < r) (hu : ∀ n, |v n| ≤ M)
    (A B : ℝ) (u : ℕ → ℝ) :
    Tendsto (fun n => denominator r t A B u v n / r^n - (A/(r-1)+u n))
      atTop (𝓝 0) := by
  have hp := zero_lt_one.trans hr
  have h1 := (tendsto_pow_atTop_atTop_of_one_lt hr).inv_tendsto_atTop
  have h2 := (leadSum hr).const_mul A
  have h3 := (smallSum hr ht h).const_mul B
  have h4 := vanish (smallPower hr ht h) (Eventually.of_forall hu)
  have he := (((h1.add h2).add h3).add h4).sub_const (A/(r-1))
  rw [zero_add,mul_zero,add_zero,add_zero,mul_one_div,sub_self] at he
  refine he.congr (fun n => ?_)
  rw [Pi.inv_apply,denominator,component]
  field_simp
  ring

theorem supercritical (hr : 1 < r) (ht : 0 ≤ t) (h : t < r)
    (ha : ∀ n, |a n| ≤ M) (hb : ∀ n, |b n| ≤ M) (hu : ∀ n, 0 ≤ u n)
    (hv : ∀ n, |v n| ≤ M) (hA : 0 < A) (B : ℝ) :
    Tendsto (fun n =>
      component r t a b n / denominator r t A B u v n - a n/(A/(r-1)+u n))
      atTop (𝓝 0) := by
  have hp := zero_lt_one.trans hr
  have h1 := vanish (smallPower hr ht h) (Eventually.of_forall hb)
  have h2 := scaled hr ht h hv A B u
  have h3 : ∀ n, A/(r-1) ≤ A/(r-1)+u n := fun n => le_add_of_nonneg_right (hu n)
  refine (ratio h1 h2 ha (div_pos hA (sub_pos.mpr hr)) h3).congr (fun n => ?_)
  rw [add_sub_cancel,component,← div_div_div_cancel_right₀ (pow_ne_zero n hp.ne')
    (r^n*a n+t^n*b n) (denominator r t A B u v n)]
  congr 2
  field_simp

end RenewableSelfRevision.HistoricalFormation.Floquet
