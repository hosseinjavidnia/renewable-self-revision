import RenewableSelfRevision.HistoricalFieldAudit.Ergodic

/-! A short-step moment estimate avoids differentiating a switched process.
The offset can depend on the very same noise as the OU innovation. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory Filter Set Topology Real

theorem displaced {ι : Type*} [Fintype ι] (y u : ι → ℝ)
    {d : ℝ} (hd : 0 < d) :
    (∑ i, (y i + u i)^2) ≤ (1+d) * (∑ i, (y i)^2) + (1+1/d) * ∑ i, (u i)^2 := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  field_simp
  nlinarith [sq_nonneg (d*y i - u i)]

theorem displaced_mean {ι A : Type*} [Fintype ι] [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {a h v z s c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (y u : A → ι → ℝ) (hy : Integrable (fun x => ∑ i, (y x i)^2) μ)
    (he : (∫ x, ∑ i, (y x i)^2 ∂μ) ≤ exp (-2*a*h)*v + h*s)
    (hu : ∀ x, (∑ i, (u x i)^2) ≤ h^2*c^2)
    (hz : z = ∫ x, ∑ i, (y x i + u x i)^2 ∂μ) :
    z ≤ (1+a*h) * (exp (-2*a*h)*v + h*s) + (1+1/(a*h)) * (h^2*c^2) := by
  let f (x) := ∑ i, (y x i + u x i)^2
  have hi := (hy.const_mul (1+a*h)).add
    (integrable_const ((1+1/(a*h)) * (h^2*c^2)))
  have hb (x) : f x ≤ (1+a*h) * (∑ i, (y x i)^2) + (1+1/(a*h)) * (h^2*c^2) :=
    (displaced (y x) (u x) (by positivity)).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hu x) (by positivity)) _)
  rw [hz]
  have h₀ : (∫ x, f x ∂μ) ≤
      ∫ x, (1+a*h) * (∑ i, (y x i)^2) + (1+1/(a*h)) * (h^2*c^2) ∂μ := by
    by_cases hi' : Integrable f μ
    · exact integral_mono hi' hi hb
    rw [integral_undef hi']
    exact integral_nonneg (fun _ => by positivity)
  refine h₀.trans ?_
  rw [integral_add (hy.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  gcongr

theorem single_drift {a h v z s c : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hz : z ≤ (1+a*h) * (exp (-2*a*h)*v + h*s) + (1+1/(a*h)) * (h^2*c^2)) :
    z ≤ exp (-a*h)*v + (1-exp (-a*h))*(1+a*h)^2*(c^2/a^2+s/a) := by
  have e : 1+a*h ≤ exp (a*h) := by rw [add_comm]; exact add_one_le_exp _
  have e' : a*h ≤ (1-exp (-a*h))*(1+a*h) := by
    have hh := mul_le_mul_of_nonneg_left e (exp_pos (-a*h)).le
    rw [← exp_add,neg_mul,neg_add_cancel,exp_zero] at hh
    rw [neg_mul]
    linarith
  calc
    _ ≤ _ := hz
    _ = (1+a*h) * exp (-2*a*h) * v + a*h*(1+a*h)*(c^2/a^2+s/a) := by field_simp; ring
    _ ≤ exp (a*h) * exp (-2*a*h) * v +
        (1-exp (-a*h))*(1+a*h)*(1+a*h)*(c^2/a^2+s/a) := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right e (exp_pos _).le) hv)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e' (by positivity)) (by positivity))
    _ = _ := by rw [← exp_add,show a*h + -2*a*h = -a*h by ring];ring

theorem mesh_drift (v : ℝ → ℝ) {a K : ℝ}
    (h : ∀ t ≥ 0, ∀ h > 0,
      v (t+h) ≤ exp (-a*h)*v t + (1-exp (-a*h))*(1+a*h)^2*K) {T : ℝ} (ht : 0 < T) :
    v T ≤ exp (-a*T)*v 0 + (1-exp (-a*T))*K := by
  have step (u : ℝ) (hu : 0 < u) (n : ℕ) :
      v (n*u) ≤ exp (-a*(n*u))*v 0 + (1-exp (-a*(n*u)))*(1+a*u)^2*K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,mul_add,exp_add]
      refine (h _ (by positivity) _ hu).trans ?_
      linarith [mul_le_mul_of_nonneg_left ih (exp_pos (-a*u)).le]
  have h0 : Tendsto (fun n : ℕ => T/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => exp (-a*T)*v 0 + (1-exp (-a*T))*(1+a*(T/n))^2*K)
      atTop (𝓝 (exp (-a*T)*v 0 + (1-exp (-a*T))*K)) := by
    simpa using ((((h0.const_mul a).const_add 1).pow 2).const_mul
      (1-exp (-a*T)) |>.mul_const K |>.const_add (exp (-a*T)*v 0))
  apply ge_of_tendsto he
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' := step (T/n) (by positivity) n
  rwa [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hn'

end RenewableSelfRevision.HistoricalFieldAudit
