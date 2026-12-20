import RenewableSelfRevision.Hardware.Commission
import RenewableSelfRevision.Learning.Trials

open Real Set MeasureTheory ProbabilityTheory Filter Topology RenewableSelfRevision.Formation RenewableSelfRevision.Learning
noncomputable section
namespace RenewableSelfRevision.Hardware.Trial

/-- S is service by the prescribed physical configuration on an
isolated copy. Service by a different retained incumbent is separate.
The two margins apply at fixed input before a fresh reversal. -/
theorem signed {A B C D e : ℝ} (ha : 0.995*0.999*0.815 ≤ A) (hb : B ≤ 0.001)
    (hc : 0.995*0.998*0.95 ≤ C) (hd : D ≤ 0.055) (he : e ≤ 0.01) :
    0.75 < A-B-2*e ∧ 0.75 < C-D-2*e ∧
    B-A+2*e < -0.75 ∧ D-C+2*e < -0.75 := by
  constructor <;> [linarith; constructor <;> [linarith;constructor <;> linarith]]

/-- Distinguish the success probability of an ordinary command from
service specifically by its prescribed alternative. Example at a
true stay, with survival also possible after failure to displace. -/
theorem ordinary {s a h v : ℝ} (hs : s ∈ Icc (0:ℝ) 0.00045)
    (ha : 0 ≤ a) (hh : h ∈ Icc (0.999:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    let incumbent := race 50 * race 5 * h
    let fallback := race 50 * race 3 * h
    let other := s*a + (1-s)*v*fallback
    0.995 ≤ v → -0.1 < other-incumbent := by
  intro incumbent fallback other hv'
  have h3 := (race_bounds (j:=3) (by norm_num)).1
  have h5 := (race_bounds (j:=50) (by norm_num)).1
  have hf : 0.732 ≤ fallback := by
    exact le_trans (by norm_num) (mul_le_mul (mul_le_mul h5.le h3.le (by norm_num)
      (by linarith)) hh.1 (by norm_num) (mul_nonneg (by linarith) (by linarith)))
  have ht := mul_le_mul (mul_le_mul (show 0.99955 ≤ 1-s by linarith [hs.2]) hv'
    (by norm_num) (by linarith [hs.2])) hf (by norm_num)
      (mul_nonneg (by linarith [hs.2]) hv.1)
  have he := mul_le_of_le_one_right (show 0 ≤ race 50 * race 5 by
    linarith [paired.1]) hh.2
  unfold other incumbent
  linarith [paired.2.1,mul_nonneg hs.1 ha]

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Filtration ℕ m}

/-- A veto is effective only when the early alarm is present. Any
incomplete comparison is a separate miss, even if an earlier pair won. -/
def allow (T : Trials μ F) (alarm : Set Ω) (n : ℕ) :=
  alarm ∩ {ω | (∀ i < n, T.keep i ω = 1) ∧ 0 < ∑ i ∈ Finset.range n, T.mark i ω}

theorem miss (T : Trials μ F) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hm : ∀ i < n, ∀ ω, T.keep i ω = 1 → d ≤ T.mean i ω) :
    μ.real {ω | (∀ i < n, T.keep i ω = 1) ∧ (∑ i ∈ Finset.range n, T.mark i ω) ≤ 0}
      ≤ exp (-(n*d^2/2)) := by
  rw [exp_neg,←one_div]
  refine (measureReal_mono ?_).trans (trial_crossing T (-d) (exp_pos _))
  rintro ω ⟨hk,hu⟩
  refine ⟨n,?_⟩
  have hh : retained T n ω = n := by
    unfold retained
    rw [Finset.sum_congr rfl (fun i hi => hk _ (Finset.mem_range.mp hi))]
    simp
  have hc : centeredScore T n ω ≤ -(n*d) := by
    have hl := Finset.sum_le_sum (s:=Finset.range n) (fun i hi =>
      hm i (Finset.mem_range.mp hi) ω (hk i (Finset.mem_range.mp hi)))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
    have he (i) (hi : i ∈ Finset.range n) : increment T i ω = T.mark i ω - T.mean i ω :=
      by rw [increment,hk _ (Finset.mem_range.mp hi),one_mul]
    rw [centeredScore,Finset.sum_congr rfl he,Finset.sum_sub_distrib]
    linarith
  rw [capital,hh,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hc hd]

theorem veto (T : Trials μ F) (alarm : Set Ω) (n : ℕ)
    (hm : ∀ i < n, ∀ ω, T.keep i ω = 1 → 0.75 ≤ T.mean i ω) :
    μ.real (allow T alarm n) ≤ μ.real alarm ∧
    μ.real (allow T alarm n)ᶜ ≤ μ.real alarmᶜ +
      μ.real {ω | ¬ ∀ i < n, T.keep i ω = 1} + exp (-(n*0.75^2/2)) := by
  refine ⟨measureReal_mono inter_subset_left,?_⟩
  apply le_trans _ (add_le_add (measureReal_union_le _ _) (miss T n (by norm_num) hm))
  exact le_trans (measureReal_mono (by intro ω; simp only [allow,mem_compl_iff,mem_inter_iff,mem_union,mem_setOf_eq,←not_lt];tauto)) (measureReal_union_le _ _)

end RenewableSelfRevision.Hardware.Trial

namespace RenewableSelfRevision.Hardware.Trial

theorem enough {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-(n*0.75^2/2)) < ε/16 := by
  have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < (0.75:ℝ)^2/2 by norm_num)))
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < ε/16 by positivity))] with n hn
  simpa [Function.comp_def,mul_div_assoc] using hn

/-- A positive block of alternate failures suffices to separate the
two programs. The lower bound is conditional on the real alarm event. -/
theorem effective {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Set Ω) (T : Set Ω)
    (n : ℕ) {p : ℝ} (ha : 0 < μ.real (A 0)) (hp : 0 < p)
    (h : ∀ i < n, p*μ.real (A i) ≤ μ.real (A (i+1))) (hf : A n ⊆ A 0 \ T) :
    0 < μ.real (A 0 \ T) := by
  have hh : 0 < μ.real (A n) := by
    clear hf
    induction n with
    | zero => exact ha
    | succ n ih => exact (mul_pos hp (ih fun i hi => h i (by omega))).trans_le (h n (by omega))
  exact hh.trans_le (measureReal_mono hf)

theorem low_report {p D N : ℝ} (hp : 1/2 ≤ p) (hd : 0 < D)
    (hD : D ≤ p+(1-p)*0.000001) (hN : p*(0.00035-0.000003) ≤ N) :
    0.00030 < N/D ∧
    0.00022 < N/D*0.99*(0.80-0.001)-0.000004-0.00001 := by
  have hh : 0.00030 < N/D := (lt_div_iff₀ hd).mpr (by linarith)
  exact ⟨hh,by linarith⟩

theorem silent_sign {A B A' B' : ℝ} (h : 0.00022 < A-B)
    (ha : |A'-A| ≤ 0.00004) (hb : |B'-B| ≤ 0.00004) :
    B'+0.00004 < A'-0.00004 := by
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]

theorem normalized {p A N : ℝ} (hp : 0 < p) :
    p*A/(p*N) = A/N := mul_div_mul_left _ _ hp.ne'

theorem prices {ε t : ℝ} (he : 0 < ε) (ht : 0 < t) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ s < t ∧
      exp (-(r*t)) ∈ Ioo (0.84:ℝ) 0.86 ∧ 1-ε/128 < exp (-(r*s)) := by
  let r := -log 0.85/t
  have hr : 0 < r := div_pos (neg_pos.mpr (log_neg (by norm_num) (by norm_num))) ht
  have hn := lt_min ht (show 0 < ε/(128*r) by positivity)
  obtain ⟨s,hs,h⟩ := exists_between hn
  have he' := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp h).2
  refine ⟨r,s,hr,hs,(lt_min_iff.mp h).1,?_,by linarith [add_one_le_exp (-(r*s))]⟩
  rw [show -(r*t) = log 0.85 by unfold r;field_simp,exp_log (by norm_num)]
  norm_num

end RenewableSelfRevision.Hardware.Trial
