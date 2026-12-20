import RenewableSelfRevision.PeriodAudit.Strict
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

abbrev Inputs := Fin 6 → ℝ
def sample : Inputs := fun i => if i.val = 0 ∨ i.val = 3 then 5 else if i.val = 1 ∨ i.val = 2 then 0.2 else 0.25
def rates (b : Inputs) (i j : Fin 6) : Driver :=
  let u := b i - 3 - b 4
  let v := b j - 3 - b 5
  ⟨(u+v)/2,(u-v)/2,b 4,b 5⟩
def joint (b : Inputs) (H : ℝ) :=
  (rates b 2 3).time H * (rates b 0 1).time H
def score (H : ℝ) (b : Inputs) := index (joint b H) H

theorem nominal (H : ℝ) (hH : 0 < H) :
    joint sample H = (symmetric (-0.4) 2.4 0.25 H (by norm_num) hH).turn := by
  have ha : rates sample 0 1 = ⟨-0.4-0.25,2.4,0.25,0.25⟩ := by
    norm_num [sample,rates]
  have hb : rates sample 2 3 = ⟨-0.4-0.25,-2.4,0.25,0.25⟩ := by
    norm_num [sample,rates]
  rw [joint,ha,hb]
  rfl
theorem measured (H : ℝ) (hH : 0 < H) : score H sample = growth (-0.4) 2.4 0.25 H := by
  rw [score,nominal H hH,coefficient _ (by norm_num)]

theorem inputs (H : ℝ) (i j : Fin 6) :
    ContinuousAt (fun b => (rates b i j).time H) sample := by
  have he : 0 < (rates sample i j).rad :=
    (Driver.allowed (d:=rates sample i j) (by norm_num [rates,sample,Driver.positive])).2.2
  have cont : Continuous (fun b => (rates b i j).rad) := by
    simp only [rates,Driver.rad]
    fun_prop
  have h1 : Continuous (fun b => (rates b i j).h) := by simp only [rates]; fun_prop
  have h2 : Continuous (fun b => (rates b i j).k) := by simp only [rates]; fun_prop
  have h3 : Continuous (fun b => (rates b i j).p) := by simp only [rates]; fun_prop
  have h4 : Continuous (fun b => (rates b i j).q) := by simp only [rates]; fun_prop
  apply continuousAt_pi.mpr
  intro l
  apply continuousAt_pi.mpr
  intro m
  fin_cases l <;> fin_cases m <;> simp [Driver.time,rates,Driver.rad] <;> fun_prop (disch:=exact he.ne')

theorem near_sample (H : ℝ) (hH : 0 < H) : ContinuousAt (score H) sample := by
  have hc : ContinuousAt (fun b => joint b H) sample := (inputs H 2 3).mul (inputs H 0 1)
  have he : 0 < large (joint sample H) := by
    rw [nominal H hH]
    have hr := roots (Season.edge (symmetric (-0.4) 2.4 0.25 H (by norm_num) hH))
    exact hr.1.trans hr.2.1
  have hl : Continuous (fun U : M => large U) := by unfold large sep; fun_prop
  exact ((hl.continuousAt.comp hc).log he.ne').div_const _

def advantage (b : Inputs) :=
  (∀ i, 0 < b i) ∧ (b 0+b 2)/2 < 3 ∧ (b 1+b 3)/2 < 3 ∧
  score 1 b < -0.10 ∧ 1.19 < score 4 b

theorem open_range : ∀ᶠ b in 𝓝 sample, advantage b := by
  have hall : ∀ᶠ b : Inputs in 𝓝 sample, ∀ i, 0 < b i := by
    apply eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt (continuous_apply i).continuousAt
      (by fin_cases i <;> norm_num [sample])
  unfold advantage
  refine hall.and (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
  · exact (show ContinuousAt (fun b : Inputs => (b 0+b 2)/2) sample by fun_prop).eventually_lt
      continuousAt_const (by norm_num [sample])
  · exact (show ContinuousAt (fun b : Inputs => (b 1+b 3)/2) sample by fun_prop).eventually_lt
      continuousAt_const (by norm_num [sample])
  · exact (near_sample _ zero_lt_one).eventually_lt continuousAt_const
      (by rw [measured _ zero_lt_one]; exact unfavorable)
  exact continuousAt_const.eventually_lt (near_sample 4 (by norm_num))
    (by rw [measured _ (by norm_num)]; exact favorable)

theorem prior (μ : MeasureTheory.Measure Inputs)
    (hp : ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball sample r)) :
    0 < μ {b | advantage b} := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (show {b | advantage b} ∈ 𝓝 sample from open_range)
  exact (hp r hr).trans_le (MeasureTheory.measure_mono h)

end RenewableSelfRevision.PeriodAudit
