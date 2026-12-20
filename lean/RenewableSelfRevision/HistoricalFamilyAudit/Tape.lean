import RenewableSelfRevision.HistoricalFamilyAudit.Physical
import RenewableSelfRevision.HistoricalFormation.Family

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit

open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal Classical

/-- 0 no launch. 1, 2 launch without recharge. 3, 4 launch with
recharge. The even positive classes carry the qualified mark. -/
def weight (a b s : ℝ) (i : Fin 5) : ℝ :=
  if i=0 then 1-a else
  if i=1 then a*(1-b)*(1-s) else
  if i=2 then a*(1-b)*s else
  if i=3 then a*b*(1-s) else a*b*s

def credit (qualified : Bool) (i : Fin 5) :=
  if qualified then i=2 ∨ i=4 else i≠0

def restart (i : Fin 5) := i=3 ∨ i=4

def select (s : ℝ) (q : Bool) := if q then s else 1

/-- Only a one-cycle law and independent innovations for the next cycle.
After a death a fresh tape may be supplied, and is never read. -/
structure Tape {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b s : ℝ) where
  ha : a ∈ Set.Ioo (0:ℝ) 1
  hb : b ∈ Set.Ioo (0:ℝ) 1
  hs : s ∈ Set.Ioc (0:ℝ) 1
  label : Ω → Fin 5
  draws : Measurable label
  shift : Ω → Ω
  seen : Measurable shift
  fresh : ∀ i,(μ.restrict {w | label w=i}).map shift =
    ENNReal.ofReal (weight a b s i) • μ

namespace Tape
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b s : ℝ} (t : Tape μ a b s)

def cell (i : Fin 5) : Set Ω := {w | t.label w=i}

theorem partition (i : Fin 5) : MeasurableSet (t.cell i) :=
  t.draws (measurableSet_singleton i)

theorem weight_nn (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (i : Fin 5) : 0 ≤ weight a b s i := by
  have ha0 := ha.1
  have hb0 := hb.1
  have hs0 := hs.1
  have ha1 := sub_pos.mpr ha.2
  have hb1 := sub_pos.mpr hb.2
  have hs1 := sub_nonneg.mpr hs.2
  unfold weight
  split_ifs <;> positivity

theorem on_cell (i : Fin 5) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ w in t.cell i,f (t.shift w) ∂μ) = weight a b s i * ∫ w,f w ∂μ := by
  rw [←integral_map t.seen.aemeasurable hf.aestronglyMeasurable]
  unfold cell
  rw [t.fresh,integral_smul_measure,ENNReal.toReal_ofReal (weight_nn t.ha t.hb t.hs _)]
  rfl

theorem split {f : Ω → ℝ} (hi : Integrable f μ)
    (g : Fin 5 → Ω → ℝ) (hg : ∀ i, Measurable (g i))
    (hf : ∀ i, ∀ᵐ w ∂(μ.restrict (t.cell i)),f w = g i (t.shift w)) :
    (∫ w,f w ∂μ) = ∑ i,weight a b s i * ∫ w,g i w ∂μ := by
  have hu : ⋃ i,t.cell i = univ := by ext w; simp [cell]
  have hd : Pairwise (Function.onFun Disjoint t.cell) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)
  have he := integral_iUnion_fintype t.partition hd (fun _ => hi.integrableOn)
  rw [hu,setIntegral_univ] at he
  rw [he]
  exact sum_congr rfl fun i _ => (integral_congr_ae (hf i)).trans (t.on_cell i (hg i))

theorem renewal (i : Fin 5) {p : Ω → Prop} (hp : ∀ᵐ w ∂μ,p w) :
    ∀ᵐ w ∂(μ.restrict (t.cell i)),p (t.shift w) := by
  have he : Measure.QuasiMeasurePreserving t.shift (μ.restrict (t.cell i)) μ := by
    refine ⟨t.seen,?_⟩
    unfold cell
    rw [t.fresh]
    intro E hE
    rw [Measure.smul_apply,hE,smul_zero]
  exact he.ae hp

def born (q : Bool) : ℕ → Set Ω
  | 0 => {w | credit q (t.label w)}
  | n+1 => {w | restart (t.label w) ∧ t.shift w ∈ born q n}

theorem observed (q : Bool) (n : ℕ) : MeasurableSet (t.born q n) := by
  induction n with
  | zero => exact t.draws (Set.to_countable {i | credit q i}).measurableSet
  | succ n ih =>
    exact (t.draws (Set.to_countable {i | restart i}).measurableSet).inter (t.seen ih)

variable [IsProbabilityMeasure μ]

theorem mass (i : Fin 5) : μ.real (t.cell i) = weight a b s i := by
  simpa [setIntegral_const] using t.on_cell i (measurable_const (a:=(1:ℝ)))

theorem first (q : Bool) : μ.real (t.born q 0) = a*select s q := by
  let f := (t.born q 0).indicator (fun _ => (1:ℝ))
  have hf : Integrable f μ := (integrable_const _).indicator (t.observed q 0)
  have eq := t.split hf (fun i _ => if credit q i then 1 else 0)
    (fun _ => measurable_const) (by
      intro i
      filter_upwards [ae_restrict_mem (t.partition i)] with w hw
      change t.label w=i at hw
      simp [f,born,indicator,hw])
  unfold f at eq
  rw [integral_indicator_const _ (t.observed q 0),smul_eq_mul,mul_one] at eq
  rw [eq]
  cases q <;> simp +decide [Fin.sum_univ_succ,credit,weight,select] <;> ring

theorem again (q : Bool) (n : ℕ) :
    μ.real (t.born q (n+1)) = a*b * μ.real (t.born q n) := by
  let f (i : ℕ) := (t.born q i).indicator (fun _ => (1:ℝ))
  have hf : Integrable (f (n+1)) μ := (integrable_const _).indicator (t.observed q _)
  have eq := t.split hf (fun i w => if restart i then f n w else 0)
    (fun i => by
      by_cases h : restart i
      · simp only [if_pos h]; exact measurable_const.indicator (t.observed q n)
      · simp [h]) (by
      intro i
      filter_upwards [ae_restrict_mem (t.partition i)] with w hw
      change t.label w=i at hw
      by_cases h : restart i <;> simp [f,born,indicator,hw,h])
  unfold f at eq
  rw [integral_indicator_const _ (t.observed q _),smul_eq_mul,mul_one] at eq
  rw [eq]
  simp +decide [Fin.sum_univ_succ,restart,weight,integral_indicator_const _ (t.observed q n)]
  ring

theorem term (q : Bool) (n : ℕ) :
    μ.real (t.born q n) = a*select s q*(a*b)^n := by
  induction n with
  | zero => simp [t.first]
  | succ n ih => rw [t.again,ih,pow_succ]; ring

end Tape
end RenewableSelfRevision.HistoricalFamilyAudit
