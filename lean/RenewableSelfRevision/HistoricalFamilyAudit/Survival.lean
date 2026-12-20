import RenewableSelfRevision.HistoricalFamilyAudit.Branch

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Branch
open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b s : ℝ} {t : Tape μ a b s} (d : Branch t)

def ray : Set Ω := {w | ∃ z : ℕ → Ω,z 0=w ∧ ∀ n,z (n+1) ∈ d.children (z n)}

omit [IsProbabilityMeasure μ] in
theorem exact_ray : d.ray = ⋂ n,d.generation n := by
  ext w
  simp only [ray,generation,mem_setOf_eq,mem_iInter,Family.ancestry]

omit [IsProbabilityMeasure μ] in
theorem measurable_ray : MeasurableSet d.ray := by
  rw [d.exact_ray]
  exact MeasurableSet.iInter d.seen

theorem finite_generations (n : ℕ) :
    let r := (1-a*b)/(a*s)
    0 < μ.real (d.generation n) ∧ (μ.real (d.generation n))⁻¹ =
      r^n + b * ∑ j ∈ range n, r^j :=
  HistoricalFormation.Family.generation (u:=fun i => μ.real (d.generation i)) t.ha t.hb t.hs.1
    (by change μ.real (d.generation 0) = 1; rw [d.law.here,measureReal_univ_eq_one]) d.recursion n

theorem survives :
    μ.real d.ray = max 0 ((a*s+a*b-1)/(a*b*s)) := by
  have hc : Tendsto (fun n => μ.real (d.generation n)) atTop (𝓝 (μ.real d.ray)) := by
    rw [d.exact_ray]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun i => (d.seen i).nullMeasurableSet)
        d.law.decreasing ⟨0,measure_ne_top μ _⟩)
  exact tendsto_nhds_unique hc (HistoricalFormation.Family.limit t.ha t.hb t.hs.1
    (by rw [d.law.here,measureReal_univ_eq_one]) d.recursion)

theorem criterion :
    0 < μ.real d.ray ↔ 1 < a*s/(1-a*b) := by
  rw [d.survives,lt_max_iff]
  have hh : a*b < 1 := (mul_lt_of_lt_one_right t.ha.1 t.hb.2).trans t.ha.2
  rw [lt_div_iff₀ (mul_pos (mul_pos t.ha.1 t.hb.1) t.hs.1),lt_div_iff₀ (sub_pos.mpr hh)]
  constructor
  · rintro (h|h) <;> linarith
  · intro h; right; linarith

theorem extinction (h : a*s/(1-a*b) ≤ 1) : ∀ᵐ w ∂μ,w ∉ d.ray := by
  have hz : μ.real d.ray = 0 := le_antisymm (not_lt.mp (d.criterion.not.mpr h.not_gt))
    measureReal_nonneg
  rw [ae_iff]
  simpa using (measureReal_eq_zero_iff (measure_ne_top μ d.ray)).mp hz

def offspring (a b s x : ℝ) :=
  HistoricalFormation.Family.attempts a b (1-s+s*x)

omit [IsProbabilityMeasure μ] in
include t in
theorem zeros {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    offspring a b s x = x ↔
    (1-x) * (a*s+a*b-1-a*b*s*(1-x)) = 0 := by
  have hh : a*b < 1 := (mul_lt_of_lt_one_right t.ha.1 t.hb.2).trans t.ha.2
  have hi : 1-s+s*x ≤ 1 := by linarith [mul_le_of_le_one_right t.hs.1.le hx.2]
  have hn := (mul_le_of_le_one_right (mul_pos t.ha.1 t.hb.1).le hi).trans_lt hh
  rw [offspring,HistoricalFormation.Family.attempts,div_eq_iff (sub_pos.mpr hn).ne']
  constructor <;> intro h <;> linarith

theorem least :
    IsLeast {x | x ∈ Set.Icc (0:ℝ) 1 ∧ offspring a b s x=x} (1-μ.real d.ray) := by
  have hq : 1-μ.real d.ray ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr measureReal_le_one,sub_le_self _ measureReal_nonneg⟩
  have hp := mul_pos (mul_pos t.ha.1 t.hb.1) t.hs.1
  refine ⟨⟨hq,(zeros (t:=t) hq).2 ?_⟩,?_⟩
  · rw [d.survives,sub_sub_cancel]
    rcases le_total ((a*s+a*b-1)/(a*b*s)) 0 with h|h
    · rw [max_eq_left h,zero_mul]
    rw [max_eq_right h,mul_div_cancel₀ _ hp.ne',sub_self,mul_zero]
  · intro y hy
    obtain ⟨hy,hf⟩ := hy
    rcases mul_eq_zero.mp ((zeros (t:=t) hy).1 hf) with h|h
    · linarith [hq.2]
    rw [d.survives]
    have he : 1-y = (a*s+a*b-1)/(a*b*s) := by
      rw [eq_div_iff hp.ne']
      linarith
    linarith [le_max_right (0:ℝ) ((a*s+a*b-1)/(a*b*s))]

end RenewableSelfRevision.HistoricalFamilyAudit.Branch
