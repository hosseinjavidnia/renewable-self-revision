import RenewableSelfRevision.Tenure.Marks

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Size Topology Perron Transport Sensitivity Markov Finset
open scoped Classical
variable {a m L U c C d : ℝ} {w : ℝ → ℝ} {X Y : ℕ → ℝ}

theorem sublinear (hw : Window w a m) (hx : Tendsto (fun n : ℕ => -log (X n)/w n)
    atTop (𝓝 c)) : Tendsto (fun n : ℕ => -log (X n)/n) atTop (𝓝 0) := by
  have he := hx.mul (hw.small.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at he
  exact he.congr' (((hw.grows.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop 0)).mono fun _ ht => div_mul_div_cancel₀ ht.ne')

theorem rare (hd : 0 < d) (hc : 0 ≤ C) (hp : ∀ᶠ n in atTop, 0 < X n)
    (hx : Tendsto (fun n : ℕ => -log (X n)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => C * exp (-d*n) / X n) atTop (𝓝 0) := by
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hd))).const_mul C
  rw [mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [hp] with _ hh using by positivity
  filter_upwards [hp,hx.eventually (gt_mem_nhds (half_pos hd)),
    eventually_gt_atTop (0:ℕ)] with n hn ht hn'
  have ht' := (div_lt_iff₀ (show (0:ℝ) < n by positivity)).mp ht
  simp only [Function.comp_apply]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  conv_lhs => rhs; rw [←exp_log hn]
  rw [←exp_sub,exp_le_exp]
  linarith

theorem bounded_cost (hw : Window w a m) (hp : ∀ᶠ n in atTop, 0 < X n)
    (hx : Tendsto (fun n : ℕ => -log (X n)/w n) atTop (𝓝 c))
    (hl : 0 < L) (hu : 0 < U)
    (hy : ∀ᶠ n in atTop, L*X n ≤ Y n ∧ Y n ≤ U*X n) :
    (∀ᶠ n in atTop, 0 < Y n) ∧ Tendsto (fun n : ℕ => -log (Y n)/w n) atTop (𝓝 c) := by
  refine ⟨(hp.and hy).mono fun _ hi => (mul_pos hl hi.1).trans_le hi.2.1,?_⟩
  have he := hx.sub (log_offset hp (hw.grows.comp tendsto_natCast_atTop_atTop) hl hu hy)
  rw [sub_zero] at he
  exact he.congr fun _ => by simp only [Function.comp_apply];ring

variable {p : ℕ → ℝ} {κ γ : ℝ} {S A V : Type*} [Fintype S] [Nonempty S] [Fintype A]
  (M : Block S A) (J : S → A → ℝ) (R : Routes M.eigen.law V) (o : S) (r : ℝ)

theorem marked (hp : Formation p κ γ) (hr : r < M.localMean J o)
    (hw : Window w a m) (h : ∀ᶠ n in atTop, 0 < mix p (normalized M R o) n)
    (hx : Tendsto (fun n : ℕ => -log (mix p (normalized M R o) n)/w n) atTop (𝓝 c)) :
    (∀ᶠ n in atTop, 0 < mix p (frequent M J R o r) n) ∧
    Tendsto (fun n : ℕ => -log (mix p (frequent M J R o r) n)/w n) atTop (𝓝 c) := by
  obtain ⟨C,d,hc,hd,he⟩ := rejection M J R o r hp hr
  apply bounded_cost hw h hx (half_pos one_pos) one_pos
  filter_upwards [h,(rare hd hc h (sublinear hw hx)).eventually
    (gt_mem_nhds (half_pos one_pos))] with n hn h'
  constructor <;> linarith [mixture M J R o r hp n,(he n).1,(he n).2,(div_lt_iff₀ hn).mp h']

theorem retained (hw : Window w a m) (h : ∀ᶠ n in atTop, 0 < X n)
    (hx : Tendsto (fun n : ℕ => -log (X n)/w n) atTop (𝓝 c))
    (hy : Tendsto (fun n : ℕ => Y n/X n) atTop (𝓝 1)) :
    (∀ᶠ n in atTop, 0 < Y n) ∧ Tendsto (fun n : ℕ => -log (Y n)/w n) atTop (𝓝 c) := by
  apply bounded_cost hw h hx (half_pos one_pos) (show (0:ℝ) < 2 by norm_num)
  filter_upwards [h,hy.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    hy.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hn hl hu
  exact ⟨((lt_div_iff₀ hn).mp hl).le,((div_lt_iff₀ hn).mp hu).le⟩

end RenewableSelfRevision.Tenure
