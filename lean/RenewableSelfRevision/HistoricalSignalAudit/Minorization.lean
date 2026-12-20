import RenewableSelfRevision.HistoricalSignalAudit.Mixture

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Mixture
open HistoricalFieldAudit MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical

variable {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    {u : ℝ} {μ : Measure W} {ν : Measure S}
    {X : W → S} {A : Set S} {H : W → ℝ}

def quiet (X : W → S) (A : Set S) (H : W → ℝ) :=
  {z : W × ℝ | X z.1 ∈ A ∧ H z.1 < z.2}

theorem measurable_quiet (hx : Measurable X) (ha : MeasurableSet A) (hh : Measurable H) :
    MeasurableSet (quiet X A H) :=
  ((hx.comp measurable_fst) ha).inter (measurableSet_lt (hh.comp measurable_fst) measurable_snd)

theorem weather (hu : 0 ≤ u) (hh : ∀ w,H w ≤ u)
    (hx : MeasurePreserving X μ ν) (ha : MeasurableSet A) :
    ENNReal.ofReal (exp (-u))*ν A ≤ (μ.prod (expMeasure 1)) (quiet X A H) := by
  letI := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have he : (X ⁻¹' A) ×ˢ Ioi u ⊆ quiet X A H :=
    fun z hz => ⟨hz.1,lt_of_le_of_lt (hh z.1) hz.2⟩
  apply le_trans _ (measure_mono he)
  rw [Measure.prod_prod,hx.measure_preimage ha.nullMeasurableSet,Remote.Entry.tail
    (by norm_num) hu,one_mul,mul_comm]

variable {m : ℕ} {p a c : ℝ} {D T : ℝ≥0}
    {P : Measure (Fin (m+1))}
    {Y : W → (Fin (m+1) × Ω)} {B : Set (Fin (m+1) × ℝ)}

theorem torus (hp : 0 < p) (hd : 0 < D) (ht : 0 < T)
    (hu : 0 ≤ u) (hh : ∀ w,H w ≤ u)
    (hy : MeasurePreserving Y μ (P.prod gaussianLimit))
    (ha : 0 ≤ a) (hm : ∀ j,ENNReal.ofReal a ≤ P {j})
    (hc : 0 ≤ c) (hl : ∀ z,c ≤ Circle.heat p (Circle.variance D T) z)
    (x : ℝ) (hb : MeasurableSet B) :
    ENNReal.ofReal (exp (-u)*((m:ℝ)+1)*p*a*c)*uniform (Fin (m+1)) p B ≤
      (μ.prod (expMeasure 1)) (quiet ((Prod.map id (Circle.angle hp D x T)) ∘ Y) B H) := by
  have he := ((MeasurePreserving.id P).prod (Circle.orientation hp D x T)).comp hy
  have hv : 0 < Circle.variance D T := by unfold Circle.variance;positivity
  have hl' := killed hp hv x hb hc hl ha hm (weather hu hh he hb)
  simpa only [Fintype.card_fin,Nat.cast_succ] using hl'

theorem certified (hp : 0 < p) (hd : 0 < D) (ht : 0 < T)
    (hu : 0 ≤ u) (Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hk : Predictor.Killed Q)
    (h : ∀ i j : Fin (m+1),i.val+1=j.val → 0 < Q i j ∧ 0 < Q j i) :
    ∃ a c : ℝ,
      IsLeast (Set.range fun z : Fin (m+1) × Fin (m+1) => Predictor.flow Q T z.1 z.2) a ∧
      IsLeast (Set.range (Circle.heat p (Circle.variance D T))) c ∧
      0 < exp (-u)*((m:ℝ)+1)*p*a*c ∧
      ∀ i (P : Measure (Fin (m+1))) [IsProbabilityMeasure P] (Y : W → Fin (m+1) × Ω)
        (H : W → ℝ), (∀ w,H w ≤ u) → MeasurePreserving Y μ (P.prod gaussianLimit) →
        (∀ j,P.real {j}=Predictor.flow Q T i j) →
        ∀ x : ℝ,∀ B : Set (Fin (m+1) × ℝ), MeasurableSet B →
        ENNReal.ofReal (exp (-u)*((m:ℝ)+1)*p*a*c)*uniform (Fin (m+1)) p B ≤
          (μ.prod (expMeasure 1)) (quiet ((Prod.map id (Circle.angle hp D x T)) ∘ Y) B H) := by
  obtain ⟨a,ha,ha'⟩ := Bonds.minimum Q hk h (show (0:ℝ) < T from ht)
  obtain ⟨c,hc,_,hc'⟩ := Circle.minimum hp (show 0 < Circle.variance D T by
    unfold Circle.variance;positivity)
  refine ⟨a,c,ha',hc',by positivity,?_⟩
  intro i P hP Y H hh hy hY x B hb
  refine torus hp hd ht hu hh hy ha.le (fun j => ?_) hc.le
    (fun z => hc'.2 (Set.mem_range_self z)) x hb
  have hj : a ≤ P.real {j} := by rw [hY];exact ha'.2 (Set.mem_range_self (i,j))
  exact (ENNReal.ofReal_le_ofReal hj).trans_eq (ENNReal.ofReal_toReal (measure_ne_top P _))

end RenewableSelfRevision.HistoricalSignalAudit.Mixture
