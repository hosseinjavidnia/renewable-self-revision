import RenewableSelfRevision.Boundary.Clocks

/-! Independent founders and a common failure. The success event can include any
specified founder age, preparation trajectory and charged service history. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Population
open MeasureTheory Set Real Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω}

def any (Z : ℝ) (N : ℕ) := 1 - (1-Z)^N

theorem independent (h : MeasurableSet A) (N : ℕ) :
    (Measure.pi (fun _ : Fin N => μ)).real {w | ∃ i, w i ∈ A} = any (μ.real A) N := by
  have he : {w : Fin N → Ω | ∃ i, w i ∈ A} = (univ.pi (fun _ : Fin N => Aᶜ))ᶜ := by
    ext w
    simp [Set.mem_pi]
  rw [he,measureReal_compl (MeasurableSet.pi (to_countable _) (fun _ _ => h.compl)),
    measureReal_univ_eq_one,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp [any,← measureReal_def,measureReal_compl h,measureReal_univ_eq_one]

private theorem logs {x : ℝ} (h : x < 1) :
    x ≤ -log (1-x) ∧ -log (1-x) ≤ x/(1-x) := by
  have hx : 0 < 1-x := sub_pos.mpr h
  have hl := log_le_sub_one_of_pos hx
  have hr := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hr
  refine ⟨by linarith, hr.trans (le_of_eq ?_)⟩
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {Z : ι → ℝ} {N : ι → ℕ} {a : ℝ}

theorem finite (hz : Tendsto Z l (𝓝 0)) (hn : Tendsto (fun i => (N i : ℝ)*Z i) l (𝓝 a)) :
    Tendsto (fun i => any (Z i) (N i)) l (𝓝 (1-exp (-a))) := by
  have h := hz.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  have hd : Tendsto (fun i => (N i : ℝ)*Z i/(1-Z i)) l (𝓝 a) := by
    simpa using hn.div ((tendsto_const_nhds (x := (1:ℝ))).sub hz) (by norm_num)
  have he : Tendsto (fun i => (N i : ℝ)*(-log (1-Z i))) l (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hn hd
    · filter_upwards [h] with i hi using mul_le_mul_of_nonneg_left (logs hi).1 (by positivity)
    filter_upwards [h] with i hi
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (logs hi).2 (by positivity)
  apply (tendsto_const_nhds.sub he.neg.rexp).congr'
  filter_upwards [h] with i hi
  simp [any, mul_neg,exp_nat_mul,exp_log (sub_pos.mpr hi)]

theorem vanishing (hz : Tendsto Z l (𝓝 0)) (hn : Tendsto (fun i => (N i : ℝ)*Z i) l (𝓝 0)) :
    Tendsto (fun i => any (Z i) (N i)) l (𝓝 0) := by
  simpa using finite hz hn

theorem growing (hz : ∀ᶠ i in l, Z i ≤ 1) (hn : Tendsto (fun i => (N i : ℝ)*Z i) l atTop) :
    Tendsto (fun i => any (Z i) (N i)) l (𝓝 1) := by
  have he := tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hn)
  have hg : Tendsto (fun i => (1-Z i)^(N i)) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    · filter_upwards [hz] with i hi using pow_nonneg (sub_nonneg.mpr hi) _
    filter_upwards [hz] with i hi
    change _ ≤ exp (-(N i * Z i))
    rw [← mul_neg,exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hi) (by linarith [add_one_le_exp (-Z i)]) _
  simpa [any] using (tendsto_const_nhds (x := (1:ℝ))).sub hg

theorem common {B : Set Ω} {c : ℝ} (hb : MeasurableSet B) (hf : c ≤ μ.real B)
    (h : Disjoint A B) : μ.real A ≤ 1-c := by
  have hm := measureReal_mono (μ := μ) (show A ⊆ Bᶜ from fun _ hx hy => Set.disjoint_left.mp h hx hy)
  rw [measureReal_compl hb,measureReal_univ_eq_one] at hm
  exact hm.trans (sub_le_sub_left hf 1)

theorem capped [l.NeBot] {f : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in l, f i ≤ 1-c) : ¬Tendsto f l (𝓝 1) := by
  intro ht
  linarith [le_of_tendsto ht h]

end RenewableSelfRevision.Boundary.Population
