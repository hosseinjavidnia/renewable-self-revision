import RenewableSelfRevision.HistoricalTransitionAudit.CycleTime

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Contacts
open ProbabilityTheory MeasureTheory Set Real Finset HistoricalDynamics Filter Topology
open scoped Classical ENNReal

abbrev Atom := Unit ⊕ ℕ × Bool × Bool × ℕ
abbrev Wire := ℝ × ℝ × Atom
abbrev Draw := ℝ × ℝ × Bool

def fair : Measure Bool := ENNReal.ofReal (1/2) • (Measure.dirac false + Measure.dirac true)

instance normalized : IsProbabilityMeasure fair where
  measure_univ := by
    simp [fair]
    exact ENNReal.inv_two_add_inv_two

def draw (k : ℝ) : Measure Draw := (expMeasure k).prod ((expMeasure k).prod fair)

def pump (θ z : Bool) : ℕ × Bool × Bool × ℕ := (4,θ,z,1+z.toNat)

def line (θ z a : Bool) := decide (a = xor θ z)

def finish (θ z a b : Bool) : Atom := if line θ z a then .inr (pump θ b) else .inl ()

def marked (θ z a : Bool) (x : Draw) : Wire :=
  (x.1, if line θ z a then x.2.1 else 0,finish θ z a x.2.2)

def endMark (w : Wire) : Atom := w.2.2

def path (k : ℝ) (θ z a : Bool) := (draw k).map (marked θ z a)

theorem sensed (θ z a : Bool) : Measurable (marked θ z a) := by
  have hh : Measurable (finish θ z a) := measurable_of_countable _
  apply measurable_fst.prodMk
  apply Measurable.prodMk _ (hh.comp measurable_snd.snd)
  split <;> fun_prop

theorem endSeen : Measurable endMark := measurable_snd.snd

theorem pathLaw {k : ℝ} (hk : 0 < k) (θ z a : Bool) : IsProbabilityMeasure (path k θ z a) := by
  letI := isProbabilityMeasure_expMeasure hk
  unfold path draw
  exact Measure.isProbabilityMeasure_map (sensed θ z a).aemeasurable

theorem endpoint {k : ℝ} (hk : 0 < k) (θ z a : Bool) (A : Set Atom) (ha : MeasurableSet A) :
    (path k θ z a).map endMark A = fair (finish θ z a ⁻¹' A) := by
  letI := isProbabilityMeasure_expMeasure hk
  rw [Measure.map_apply endSeen ha,path,Measure.map_apply (sensed θ z a) (endSeen ha)]
  have he : marked θ z a ⁻¹' (endMark ⁻¹' A) =
      (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ (finish θ z a ⁻¹' A)) := by
    ext x
    simp [marked,endMark]
  rw [he,draw,Measure.prod_prod,Measure.prod_prod]
  simp

theorem mixture {k : ℝ} (hk : 0 < k) (θ z a : Bool) :
    (path k θ z a).map endMark =
      if line θ z a then ENNReal.ofReal (1/2) •
        (Measure.dirac (Sum.inr (pump θ false)) + Measure.dirac (Sum.inr (pump θ true)))
      else Measure.dirac (Sum.inl ()) := by
  ext A ha
  rw [endpoint hk _ _ _ _ ha]
  by_cases h : line θ z a
  · simp [fair,finish,h,Set.indicator,Measure.dirac_apply' _ ha,Measure.dirac_apply' _
      ((measurable_of_countable (finish θ z a)) ha)]
  by_cases hn : (Sum.inl () : Atom) ∈ A
  · have hh : finish θ z a ⁻¹' A = Set.univ := by ext b;simp [finish,h,hn]
    rw [hh,measure_univ]
    simp [h,hn,Measure.dirac_apply' _ ha]
  have hh : finish θ z a ⁻¹' A = ∅ := by ext b;simp [finish,h,hn]
  simp [hh,h,hn,Measure.dirac_apply' _ ha]

theorem paid (θ z : Bool) :
    (pump θ z).1=4 ∧ 4+z.toNat = 3+(pump θ z).2.2.2 ∧
    0 < (pump θ z).2.2.2 ∧ ((4:ℕ)-1-1-1=1) ∧ (1:ℕ)+3=4 := by
  simp [pump]
  omega

theorem nonproduct (θ : Bool) :
    let a := fun z => (pump θ z).2.2.1=true
    let b := fun z => (pump θ z).2.2.2=2
    fair.real {z | a z ∧ b z} ≠ fair.real {z | a z} * fair.real {z | b z} := by
  have hh : fair.real {true}=1/2 := by norm_num [fair,measureReal_def]
  have ha : {z | (pump θ z).2.2.1=true} = {true} := by ext z;cases z <;> simp [pump]
  have hb : {z | (pump θ z).2.2.2=2} = {true} := by ext z;cases z <;> simp [pump]
  have hc : {z | (pump θ z).2.2.1=true ∧ (pump θ z).2.2.2=2} = {true} := by
    ext z;cases z <;> simp [pump]
  dsimp only
  rw [ha,hb,hc,hh]
  norm_num

end RenewableSelfRevision.HistoricalTransitionAudit.Contacts
