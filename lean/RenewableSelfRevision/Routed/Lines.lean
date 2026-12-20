import RenewableSelfRevision.Routed.Labels
import RenewableSelfRevision.Perron.Bounded

/-! Line classification is computed from the finite lists. Neither a
readiness probability nor a successful run is used in the classification. -/
noncomputable section
namespace RenewableSelfRevision.Routed
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve
open scoped Classical
variable {S A V : Type*} [Fintype S] [Fintype A] [Fintype V] {Q : Law S A}
    (R : Routes Q V) (o : S)

def load (l : R.Label o) :=
  (R.lifted o).center (R.start o) ((R.lifted o).row (net (R.lists o l)))

theorem load_eq (l : R.Label o) :
    load R o l = (R.lifted o).mean (R.start o) ((R.lifted o).row (net (R.lists o l))) := by
  rw [load,center,mean_weight]
  rfl

def moving (l : R.Label o) := Perron.positiveCircuit (R.lifted o) (net (R.lists o l))

abbrev CriticalLine := {l : R.Label o // load R o l = 0 ∧ moving R o l}
abbrev SurplusLine := {l : R.Label o // load R o l < 0}
abbrev FixedLine := {l : R.Label o // ¬moving R o l}

def critical (l : CriticalLine R o) := R.lists o l.val
def surplus (l : SurplusLine R o) := R.lists o l.val
def fixed (l : FixedLine R o) := R.lists o l.val

theorem critical_center (l : CriticalLine R o) :
    (R.lifted o).center (R.start o) ((R.lifted o).row (net (critical R o l))) = 0 :=
  l.property.1

theorem surplus_mean (l : SurplusLine R o) :
    (R.lifted o).center (R.start o) ((R.lifted o).row (net (surplus R o l))) < 0 :=
  l.property

theorem actually_circulates (h : Nonempty (CriticalLine R o)) :
    circulating (R.lifted o) (critical R o) := by
  obtain ⟨l⟩ := h
  exact ⟨l,l.property.2⟩

theorem funding (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0) :
    ∀ᶠ B in atTop, ∀ z w, (R.lifted o).admissible z w →
      (∀ j, funded B B ((R.lifted o).book (surplus R o j) z w)) →
      (∀ j, funded B B ((R.lifted o).book (critical R o j) z w)) →
      R.paid B (R.mode o z) (fun _ => B) w := by
  have hh := Perron.bounded_channels (R.lifted o) (fixed R o) (fun l => l.property)
  filter_upwards [hh,R.sufficient_eventually,eventually_ge_atTop (0:ℝ)] with B hb hs hp
  intro z w hw h1 h2
  apply (reduce R o hcut hs hp z w hw).mpr
  intro l
  rcases (hmean l).lt_or_eq with hl|hl
  · simpa only [Pi.zero_apply,sub_zero] using h1 ⟨l,hl⟩
  · by_cases hm : moving R o l
    · simpa only [Pi.zero_apply,sub_zero] using h2 ⟨l,hl,hm⟩
    · exact hb z w hw ⟨l,hm⟩

end RenewableSelfRevision.Routed
