import RenewableSelfRevision.Hardware.Attachment
open Set Real MeasureTheory RenewableSelfRevision.Learning
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- Two rates with a common clock, weights w:v. This factorisation
holds for every cutoff and both marks. -/
theorem colour {w v l : ℝ} (hw : 0 < w) (hv : 0 < v) (hl : 0 < l) (t : ℝ) :
    let k := l*w/(w+v)
    let r := l*v/(w+v)
    k + r = l ∧ repair k r t = w/(w+v)*(1-exp (-(l*t))) := by
  intro k r
  have he : k+r = l := by unfold k r; rw [←add_div,←mul_add,mul_div_cancel_right₀ _ (by positivity)]
  exact ⟨he,by rw [repair_eq k r t (he ▸ hl),he];unfold k;field_simp⟩

theorem repeated_contact {L : ℕ} (hL : 0 < L) :
    let d := ⌈log L / log 2⌉₊
    let j := d*log 2 - log L
    j ∈ Ico (0:ℝ) (log 2) ∧ exp (d*log 2) = L*exp j ∧
    (d:ℝ) ≤ (1+1/log 2)*(1+log L) := by
  intro d j
  have he : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hh : 0 < log 2 := log_pos (by norm_num)
  have hl := log_nonneg he
  have ht := Nat.ceil_lt_add_one (div_nonneg hl hh.le)
  change (d:ℝ) < _ at ht
  have ht' := (lt_div_iff₀ hh).mp (show (d:ℝ)-1 < log L / log 2 by linarith)
  refine ⟨⟨sub_nonneg.mpr ((div_le_iff₀ hh).mp (Nat.le_ceil _)),by unfold j;linarith⟩,?_,?_⟩
  · rw [show (d:ℝ)*log 2 = log L + j by unfold j;ring,exp_add,exp_log (by linarith)]
  field_simp
  nlinarith [mul_nonneg hl hh.le]

def body (L : ℕ) (j : Fin (L-1) → ℝ) :=
  ∏ i, exp (log L + j i)/(exp (log L + j i)+1)

theorem aligned {L : ℕ} (hL : 0 < L) {J : ℝ} (j : Fin (L-1) → ℝ)
    (hj : ∀ i, -J ≤ j i) {r l h : ℝ} (hr : r ∈ Icc l h) :
    exp (-(exp J)) ≤ (1+exp J/L)⁻¹^(L-1) ∧
    (1+exp J/L)⁻¹^(L-1) ≤ body L j ∧
    body L j*(1-h) ≤ body L j*(1-r) ∧ body L j*l ≤ body L j*r := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hb : 0 ≤ body L j := Finset.prod_nonneg fun i _ => by positivity
  refine ⟨?_,?_,mul_le_mul_of_nonneg_left (sub_le_sub_left hr.2 _) hb,mul_le_mul_of_nonneg_left hr.1 hb⟩
  · rw [exp_neg, inv_pow, inv_le_inv₀ (exp_pos _) (by positivity)]
    calc
      _ ≤ exp (exp J/L)^(L-1) := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (exp J/L)]) _
      _ ≤ exp (exp J/L)^L := pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (by omega)
      _ = _ := by rw [←Real.exp_nat_mul,mul_div_cancel₀ _ hl.ne']
  have he : (1+exp J/L)⁻¹^(L-1) = ∏ _ : Fin (L-1), (1+exp J/L)⁻¹ := by simp
  rw [he,body]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
  rw [exp_add,exp_log hl,←one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := Real.one_le_exp_iff.mpr (show 0 ≤ j i + J by linarith [hj i])
  rw [exp_add] at hh
  field_simp
  linarith


/-- The window allows n positions, n=L+2 for the longest extension.
The same result can be used conditionally on an intact colour sequence. -/
theorem growth_window {M : ℝ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 0 < n) (W : Fin n → Ω → ℝ)
    (hi : ∀ i, Integrable (W i) μ) (hm : ∀ i, Measurable (W i)) (hp : ∀ i x, 0 ≤ W i x)
    (hw : ∀ i, (∫ x, W i x ∂μ) ≤ 1/l) :
    1-1/M ≤ μ.real {x | (∑ i, W i x) < M*n/l} := by
  let T (x : Ω) := ∑ i, W i x
  have he : (∫ x, T x ∂μ) ≤ (n:ℝ)/l := by
    unfold T
    rw [integral_finset_sum _ (fun i _ => hi i)]
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hw i)).trans_eq ?_
    simp [div_eq_mul_inv]
  have hw' := (mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=T)
    (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => hp i x)
    (integrable_finset_sum _ fun i _ => hi i) (M*n/l)).trans he
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : μ.real {x | M*n/l ≤ T x} ≤ 1/M :=
    (mul_le_mul_iff_right₀ (show (0:ℝ) < M*n/l by positivity)).mp (hw'.trans_eq (by field_simp))
  have he' : Measurable T := Finset.measurable_fun_sum _ fun i _ => hm i
  rw [show {x | (∑ i, W i x) < M*n/l} = {x | M*n/l ≤ T x}ᶜ by ext;simp [T],
      measureReal_compl (measurableSet_le measurable_const he'),measureReal_univ_eq_one]
  linarith

theorem feeding {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 0 < n) (W : Fin n → Ω → ℝ)
    (hi : ∀ i, Integrable (W i) μ) (hm : ∀ i, Measurable (W i)) (hp : ∀ i x, 0 ≤ W i x)
    (hw : ∀ i, (∫ x, W i x ∂μ) ≤ 1/l) :
    3/4 ≤ μ.real {x | (∑ i, W i x) < 4*n/l} := by
  convert growth_window (M:=4) (by norm_num) μ hl hn W hi hm hp hw using 1
  norm_num

theorem parallel_budget {n L d C w s p t loss : ℝ}
    (hn : 0 ≤ n) (hl : 1 ≤ L) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (ht : 0 ≤ t)
    (hc' : d ≤ C*(1+log L)) (hw' : w ≤ C*L*(1+log L))
    (hs' : s ≤ C*L*(1+d)) (hp' : p ≤ C*L*(1+d)) (ht' : t ≤ C*L) (hloss' : loss ≤ C/L) :
    n*s ≤ C*(1+C)*n*L*(1+log L) ∧
    n*(w+p*t) ≤ (C+C^2*(1+C))*n*L^2*(1+log L) ∧
    exp (-(C*C)) ≤ exp (-(loss*t)) := by
  have he : 0 < L := by linarith
  have hg := log_nonneg hl
  have hd' : 1+d ≤ (1+C)*(1+log L) := by linarith
  refine ⟨?_,?_,exp_le_exp.mpr (neg_le_neg ((mul_le_mul hloss' ht' ht (by positivity)).trans_eq
    (by field_simp)))⟩
  · calc
      _ ≤ n*(C*L*(1+d)) := by gcongr
      _ ≤ n*(C*L*((1+C)*(1+log L))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ n*(C*L*(1+log L)+C*L*(1+d)*(C*L)) := by gcongr
    _ ≤ n*(C*L^2*(1+log L)+C*L*((1+C)*(1+log L))*(C*L)) := by
      have : L ≤ L^2 := by nlinarith
      gcongr
    _ = _ := by ring

end RenewableSelfRevision.Hardware
