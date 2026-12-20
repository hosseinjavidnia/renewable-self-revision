import RenewableSelfRevision.Ensemble.Order

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Topology

variable {α : Type*} {l : Filter α} {x y w : α → ℝ} {a b c : ℝ}

theorem log_offset (hx : ∀ᶠ i in l, 0 < x i)
    (hw : Tendsto w l atTop) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ i in l, a*x i ≤ y i ∧ y i ≤ b*x i) :
    Tendsto (fun i => (log (y i) - log (x i)) / w i) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x:=log a)).div_atTop hw)
    ((tendsto_const_nhds (x:=log b)).div_atTop hw)
  · filter_upwards [hx,h,hw.eventually (eventually_gt_atTop 0)] with i hi h' hw'
    apply div_le_div_of_nonneg_right _ hw'.le
    rw [le_sub_iff_add_le,← log_mul ha.ne' hi.ne']
    exact log_le_log (mul_pos ha hi) h'.1
  · filter_upwards [hx,h,hw.eventually (eventually_gt_atTop 0)] with i hi h' hw'
    apply div_le_div_of_nonneg_right _ hw'.le
    rw [sub_le_iff_le_add,← log_mul hb.ne' hi.ne']
    exact log_le_log ((mul_pos ha hi).trans_le h'.1) h'.2

variable {Z P : ℝ → ℕ → ℝ} {X : ℕ → ℝ} {R : ℝ}

def factor (X : ℕ → ℝ) (a T : ℝ) (n : ℕ) := exp (n*a-T) * X n

structure Matches (Z P : ℝ → ℕ → ℝ) (X : ℕ → ℝ) (a : ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < X n
  bounds : ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ n in atTop, ∀ T : ℝ, 0 ≤ T →
    L * factor X a T n ≤ Z T n / P T n ∧ Z T n / P T n ≤ U * factor X a T n

theorem same_age {e d : ℝ} (he : 0 < e) (hd : 0 < d) (z p : ℝ) (n : ℕ) :
    (z*e^n/d) / (p*e^n/d) = z/p := by
  rw [div_div_div_cancel_right₀ hd.ne',mul_div_mul_right _ _ (pow_pos he n).ne']

theorem founding {A : ℝ → ℝ} {S : ℕ → ℝ} {L U l u : ℝ}
    (hr : 0 < R) (hb : 0 < b) (hs : ∀ᶠ n in atTop, 0 < S n)
    (hl : 0 < L) (hu : 0 < U) (hl' : 0 < l) (hu' : 0 < u)
    (h : ∀ᶠ n in atTop, ∀ T : ℝ, 0 ≤ T → 0 < A T ∧
        L*(A T*exp (-T)*S n) ≤ Z T n ∧ Z T n ≤ U*(A T*exp (-T)*S n) ∧
        l*(A T*b^n) ≤ P T n ∧ P T n ≤ u*(A T*b^n)) :
    Matches Z P (fun n => S n/R^n) (log (R/b)) := by
  refine ⟨hs.mono fun n hn => div_pos hn (pow_pos hr n),L/u,U/l,
    div_pos hl hu',div_pos hu hl',?_⟩
  filter_upwards [hs,h] with n hn h'
  intro T hT
  obtain ⟨ha,hz,hz',hp,hp'⟩ := h' T hT
  have hp0 : 0 < P T n := lt_of_lt_of_le (by positivity) hp
  have hf : factor (fun i => S i/R^i) (log (R/b)) T n =
      (A T * exp (-T) * S n) / (A T * b^n) := by
    rw [factor,sub_eq_add_neg,exp_add,exp_nat_mul,exp_log (by positivity),div_pow]
    field_simp
  rw [hf,div_mul_div_comm,div_mul_div_comm U]
  exact ⟨div_le_div₀ (le_trans (by positivity) hz) hz hp0 hp',
    div_le_div₀ (by positivity) hz' (by positivity) hp⟩

theorem Matches.expansion (h : Matches Z P X a) {v : ℝ → ℝ}
    (hv : Tendsto v atTop atTop)
    (he : Tendsto (fun n : ℕ => -log (X n)/v n) atTop (𝓝 c))
    {n : α → ℕ} {T : α → ℝ} (hn : Tendsto n l atTop) (ht : ∀ᶠ i in l, 0 ≤ T i) :
    Tendsto (fun i => (log (Z (T i) (n i) / P (T i) (n i)) -
      (n i*a - T i)) / v (n i)) l (𝓝 (-c)) := by
  obtain ⟨L,U,hL,hU,hb⟩ := h.bounds
  have hh := log_offset (x:=fun i => factor X a (T i) (n i))
    (y:=fun i => Z (T i) (n i)/P (T i) (n i))
    ((hn.eventually h.positive).mono fun _ hi => mul_pos (exp_pos _) hi)
    ((hv.comp tendsto_natCast_atTop_atTop).comp hn) hL hU
    ((hn.eventually hb).and ht |>.mono fun _ hi => hi.1 _ hi.2)
  have he' := hh.sub (he.comp hn)
  rw [zero_sub] at he'
  apply he'.congr'
  filter_upwards [hn.eventually h.positive] with i hi
  simp only [Function.comp_apply,factor,log_mul (exp_pos _).ne' hi.ne',log_exp]
  ring

end RenewableSelfRevision.Tenure
