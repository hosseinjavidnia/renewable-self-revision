import RenewableSelfRevision.HistoricalFamilyAudit.Tape

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Tape
open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b s : ℝ} (t : Tape μ a b s)

def count (q : Bool) (w : Ω) : ℕ :=
  ⌊(∑' n,(t.born q n).indicator (1 : Ω → ℝ≥0∞) w).toReal⌋₊

theorem countable (q : Bool) : Measurable (t.count q) :=
  ((Measurable.ennreal_tsum (fun n =>
    measurable_const.indicator (t.observed q n))).ennreal_toReal).nat_floor

theorem finite_sum (q : Bool) (w : Ω) (h : ∀ᶠ n in atTop,w ∉ t.born q n) :
    HasSum (fun n => (t.born q n).indicator (1 : Ω → ℝ) w) (t.count q w:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let B := (range N).filter (fun n => w ∈ t.born q n)
  have he : t.count q w=B.card := by
    have H := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
      (f:=fun n => (t.born q n).indicator (1 : Ω → ℝ≥0∞) w)
      (s:=B) (by
        intro n hn
        apply indicator_of_notMem
        intro hw
        have hlt : n < N := lt_of_not_ge (fun hh => hN n hh hw)
        exact hn (mem_filter.mpr ⟨mem_range.mpr hlt,hw⟩))
    have ha (n : ℕ) (hn : n ∈ B) :
        (t.born q n).indicator (1 : Ω → ℝ≥0∞) w = 1 :=
      indicator_of_mem (mem_filter.mp hn).2 _
    rw [count,H.tsum_eq,sum_congr rfl ha]
    simp
  rw [he]
  have hb (n : ℕ) (hn : n ∈ B) :
      (t.born q n).indicator (1 : Ω → ℝ) w = 1 :=
    indicator_of_mem (mem_filter.mp hn).2 _
  have H := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (f:=fun n => (t.born q n).indicator (1 : Ω → ℝ) w)
    (s:=B) (by
      intro n hn
      apply indicator_of_notMem
      intro hw
      have hlt : n < N := lt_of_not_ge (fun hh => hN n hh hw)
      exact hn (mem_filter.mpr ⟨mem_range.mpr hlt,hw⟩))
  rw [sum_congr rfl hb] at H
  simpa using H

variable [IsProbabilityMeasure μ]

theorem expected (q : Bool) :
    HasSum (fun n => μ.real (t.born q n)) (a*select s q/(1-a*b)) := by
  have hh : a*b < 1 := (mul_lt_of_lt_one_right t.ha.1 t.hb.2).trans t.ha.2
  simp_rw [t.term]
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (mul_pos t.ha.1 t.hb.1).le hh).mul_left _

theorem terminated (q : Bool) :
    ∀ᵐ w ∂μ, ∀ᶠ n in atTop,w ∉ t.born q n := by
  have hh := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg)
    (t.expected q).summable
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at hh
  exact ae_eventually_notMem (ne_top_of_lt (hh ▸ ENNReal.ofReal_lt_top))

theorem total (q : Bool) :
    ∀ᵐ w ∂μ, HasSum (fun n => (t.born q n).indicator (1 : Ω → ℝ) w) (t.count q w:ℝ) :=
  (t.terminated q).mono fun w => t.finite_sum q w

theorem mean (q : Bool) :
    Integrable (fun w => (t.count q w:ℝ)) μ ∧
    Family.mean μ (t.count q) = a*select s q/(1-a*b) :=
  Family.tick_total (t.countable q) (t.observed q) (t.total q) (t.expected q)

theorem slice (q : Bool) (i : Fin 5) :
    ∀ᵐ w ∂μ.restrict (t.cell i),t.count q w =
      (if credit q i then 1 else 0) +
      (if restart i then t.count q (t.shift w) else 0) := by
  filter_upwards [ae_restrict_mem (t.partition i),ae_restrict_of_ae (t.total q),
    t.renewal i (t.total q)] with w hw h1 h2
  change t.label w=i at hw
  have he := h1.summable.tsum_eq_zero_add
  rw [h1.tsum_eq] at he
  have hx (n : ℕ) : (t.born q (n+1)).indicator (1:Ω → ℝ) w =
      if restart i then (t.born q n).indicator (1:Ω → ℝ) (t.shift w) else 0 := by
    by_cases h : restart i <;> simp [born,indicator,h,hw]
  simp_rw [hx] at he
  have h0 : (t.born q 0).indicator (1:Ω → ℝ) w = if credit q i then 1 else 0 := by
    simp [born,indicator,hw]
  rw [h0] at he
  apply Nat.cast_injective (R:=ℝ)
  by_cases h : restart i
  · simpa [h,h2.tsum_eq,apply_ite] using he
  · simpa [h,apply_ite] using he

end RenewableSelfRevision.HistoricalFamilyAudit.Tape
