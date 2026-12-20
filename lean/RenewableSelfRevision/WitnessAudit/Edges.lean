import RenewableSelfRevision.WitnessAudit.Cuts
import Mathlib.Probability.Independence.Basic
noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Graph
open Finset MeasureTheory Real ProbabilityTheory
open scoped Classical
variable {S : Type} [Fintype S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {E : Ω → S → S → Prop}

def absent (E : Ω → S → S → Prop) (ij : S × S) := {w | ¬ E w ij.1 ij.2}

structure Edges (E : Ω → S → S → Prop) (μ : Measure Ω) (p : ℝ) : Prop where
  meas : ∀ i, MeasurableSet (absent E i)
  indep : iIndepSet (absent E) μ
  chance : ∀ i j, i ≠ j → μ.real (absent E (i,j)) = 1-p

omit [Fintype S] in
theorem Edges.absences (h : Edges E μ p) (L : Finset (S × S))
    (hl : ∀ i ∈ L, i.1 ≠ i.2) : μ.real (⋂ t ∈ L, absent E t) = (1-p)^L.card := by
  rw [measureReal_def,h.indep.meas_biInter,ENNReal.toReal_prod]
  exact (prod_congr (s₂:=L) (g:=fun _ => 1-p) rfl
    (fun t ht => h.chance _ _ (hl _ ht))).trans (prod_const _)

omit [MeasurableSpace Ω] in
theorem noexit (E : Ω → S → S → Prop) (A : Finset S) :
    closed E A = ⋂ t ∈ A ×ˢ Aᶜ, absent E t := by
  ext w
  simp [closed,absent,Prod.forall]
  exact ⟨fun h a b ha hb => h a ha b hb,fun h a ha b hb => h a b ha hb⟩

theorem Edges.cut (h : Edges E μ p) (A : Finset S) :
    μ.real (closed E A) = (1-p)^(A.card * Aᶜ.card) := by
  rw [noexit,h.absences,card_product]
  intro i hi he
  have hh := mem_product.mp hi
  exact mem_compl.mp hh.2 (he ▸ hh.1)

theorem Edges.high (h : Edges E μ p) (hm : 1 < Fintype.card S) (hu : p ≤ 1)
    (hl : 4*log (Fintype.card S)/Fintype.card S ≤ p) :
    1-2/((Fintype.card S:ℝ)-1) ≤ μ.real (bad E)ᶜ := by
  haveI := h.indep.isProbabilityMeasure
  have he (A : Finset S) : MeasurableSet (closed E A) := by
    rw [noexit]
    exact .iInter fun t => .iInter fun _ => h.meas t
  have hb : MeasurableSet (bad E) :=
    .iUnion fun _ => .iUnion fun _ => .iUnion fun _ => .iUnion fun _ =>
      (he _).union (he _)
  rw [measureReal_compl hb,measureReal_univ_eq_one]
  exact sub_le_sub_left (rare hm hu hl h.cut) _

def inbound (E : Ω → S → S → Prop) (t : S) :=
  (⋂ i ∈ univ.erase t, absent E (i,t))ᶜ

theorem Edges.incoming (h : Edges E μ p) (t : S) :
    μ.real (inbound E t) = 1-(1-p)^(Fintype.card S - 1) := by
  haveI := h.indep.isProbabilityMeasure
  have he : MeasurableSet (⋂ i ∈ univ.erase t, absent E (i,t)) :=
    .iInter fun _ => .iInter fun _ => h.meas _
  have hx : (⋂ i ∈ univ.erase t, absent E (i,t)) =
      ⋂ u ∈ (univ.erase t) ×ˢ ({t}:Finset S), absent E u := by
    ext v
    constructor
    · intro h'
      refine Set.mem_iInter₂.mpr fun j hj => ?_
      obtain ⟨ha,hb⟩ := mem_product.mp hj
      change v ∈ absent E (j.1,j.2)
      rw [mem_singleton.mp hb]
      exact Set.mem_iInter₂.mp h' j.1 ha
    intro h'
    exact Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp h' (i,t)
      (mem_product.mpr ⟨hi,mem_singleton_self _⟩)
  unfold inbound
  rw [measureReal_compl he,measureReal_univ_eq_one,hx,h.absences,card_product,
    card_erase_of_mem (mem_univ t),card_univ,card_singleton,mul_one]
  intro i hi
  obtain ⟨hl,hr⟩ := mem_product.mp hi
  rw [mem_singleton] at hr
  rw [hr]
  exact (mem_erase.mp hl).1

def source (L : Set S) := {i : S × S | i.2 ∈ L}

omit [MeasurableSpace Ω] in
theorem from_set (L : Set S) (E : Ω → S → S → Prop) (i : S) (hi : i ∈ L) :
    MeasurableSet[MeasurableSpace.generateFrom {t | ∃ n ∈ source L, absent E n = t}] (inbound E i) :=
  MeasurableSet.compl (.iInter fun j => .iInter fun _ =>
    MeasurableSpace.measurableSet_generateFrom ⟨(j,i),hi,rfl⟩)

omit [MeasurableSpace Ω] in
theorem all_set (A : Finset S) (E : Ω → S → S → Prop) :
    MeasurableSet[MeasurableSpace.generateFrom {t | ∃ n ∈ source (A:Set S), absent E n = t}]
      (⋂ j ∈ A, inbound E j) :=
  MeasurableSet.iInter fun j => .iInter fun hj => from_set (A:Set S) E j hj

theorem Edges.all (h : Edges E μ p) (A : Finset S) :
    μ.real (⋂ i ∈ A, inbound E i) = (1-(1-p)^(Fintype.card S - 1))^A.card := by
  haveI := h.indep.isProbabilityMeasure
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hd : Disjoint (source {i}) (source (A:Set S)) := by
      exact Set.disjoint_left.mpr fun j hj hj' =>
        hi ((show j.2 = i from hj) ▸ (show j.2 ∈ A from hj'))
    have hm := (h.indep.indep_generateFrom_of_disjoint h.meas _ _ hd).indepSet_of_measurableSet
      (from_set {i} E i rfl)
      (all_set A E)
    rw [Finset.set_biInter_insert,measureReal_def,hm.measure_inter_eq_mul,
      ENNReal.toReal_mul,←measureReal_def,←measureReal_def,h.incoming,ih,card_insert_of_notMem hi,pow_succ']

theorem Edges.necessary (h : Edges E μ p) (t : S) (A : Set Ω)
    (ha : ∀ w ∈ A, ∀ j, Relation.ReflTransGen (E w) t j) :
    μ.real A ≤ (1-(1-p)^(Fintype.card S - 1))^(Fintype.card S - 1) := by
  haveI := h.indep.isProbabilityMeasure
  have hh := h.all (univ.erase t)
  rw [card_erase_of_mem (mem_univ t),card_univ] at hh
  rw [← hh]
  refine measureReal_mono (fun w hw => Set.mem_iInter₂.mpr fun j hj hno => ?_)
  have ht := (mem_erase.mp hj).1
  obtain ⟨x,hx,y,hy,he⟩ := HistoricalFormation.outgoing (E w) t
    (show t ∈ univ.erase j by simp [Ne.symm ht]) (t:=j) (by simp) (ha w hw j)
  have heq : y = j := by simpa using hy
  subst y
  exact Set.mem_iInter₂.mp hno x hx he
end RenewableSelfRevision.WitnessAudit.Graph
