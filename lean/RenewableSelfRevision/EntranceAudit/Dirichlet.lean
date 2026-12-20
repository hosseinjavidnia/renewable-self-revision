import RenewableSelfRevision.EntranceAudit.Boundary
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

variable {f g : Y → ℝ} {M l : ℝ}

omit [PolishSpace Y] [BorelSpace Y] in
theorem interior (he : ∀ y, y ∉ B → y ∉ D → g y = l*f y) (x : Y) {t : ℝ} (ht : 0 ≤ t) :
    P.mean x B D g t = l * P.mean x B D f t := by
  rw [mean,mean,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [untilExit,indicator,mem_setOf_eq,max_eq_left ht]
  split
  · rename_i h
    obtain ⟨hb,hd⟩ := lt_min_iff.mp h
    exact he _ (fun hx => hb.not_ge (before ht hx)) (fun hx => hd.not_ge (before ht hx))
  rw [mul_zero]

/-- Weak stopped-generator identity on finite deterministic horizons.
The generator acts only before the exit. It has no discount here. -/
def dynkin (B D : Set Y) (f g : Y → ℝ) (x : Y) :=
  ∀ t, 0 ≤ t → (∫ w, P.held B D f t w ∂P.law x) =
    f x + ∫ s in Ioc 0 t, P.mean x B D g s

theorem dirichlet (hb : IsClosed B) (hd : MeasurableSet D)
    (hf : Measurable f) (hm : 0 ≤ M) (h : ∀ y, ‖f y‖ ≤ M)
    (hB : ∀ y ∈ B, f y = 1) {x : Y} (hD : ∀ᵐ w ∂P.law x, P.clears B D f w)
    (hl : 0 < l) (he : ∀ y, y ∉ B → y ∉ D → g y = l*f y)
    (hg : P.dynkin B D f g x) :
    f x = ∫ s, discount l s ∂P.success x B D := by
  refine Kernel.resolvent hl (P.nonnegative hb.measurableSet x)
    (P.seen_mean hb.measurableSet hd hf x) (fun t _ => P.bounded_mean hm h x t)
    (fun t ht => ?_)
  rw [←P.decompose hb hd hf hm h hB hD ht, hg t ht,Kernel.untilTime,Kernel.timeLaw,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
  exact congrArg (f x + ·) (setIntegral_congr_fun measurableSet_Ioc
    (fun s hs => P.interior he x (le_of_lt hs.1)))

theorem transform (hb : MeasurableSet B) (x : Y) (l : ℝ) :
    (∫ s, discount l s ∂P.success x B D) =
      ∫ w in P.goodEnd B D, Real.exp (-l*(P.hit B w).toReal) ∂P.law x := by
  rw [success,integral_map (P.seen hb).aemeasurable.ennreal_toReal
    (by unfold discount;fun_prop)]
  rfl

theorem identifies (hb : MeasurableSet B) (x : Y)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hn : ∀ᵐ s ∂ν, 0 ≤ s)
    (ht : ∀ u > 0, (∫ s, discount u s ∂P.success x B D) =
       ∫ s, discount u s ∂ν) : P.success x B D = ν := by
  refine laplaceUnique (P.nonnegative hb x) hn ?_
  intro t h
  simpa only [discount,neg_neg,ProbabilityTheory.mgf,id_eq] using ht (-t) (neg_pos.mpr h)

end Process
end RenewableSelfRevision.EntranceAudit
