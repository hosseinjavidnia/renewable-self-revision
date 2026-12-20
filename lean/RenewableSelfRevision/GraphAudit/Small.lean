import RenewableSelfRevision.GraphAudit.Disappear
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

open Filter Topology
def varied (k : Rates) (w : Set.Ioi (0:ℝ)) : Rates := { k with exit := w, he := w.property }

theorem approach {ι : Type*} {l : Filter ι} (w : ι → Set.Ioi (0:ℝ))
    (hw : Tendsto (fun i => (w i:ℝ)) l (𝓝 0)) (hg : reachable R s k)
    (r : S) (E : ℕ) {x : State S} (ha : Good E x) :
    Tendsto (fun i => mass R s r (varied k (w i)) E x) l (𝓝 1) := by
  let L := cap k (Fintype.card S)
  let C := spread (floor k) L (Fintype.card S + 1 + E)
  have ht : Tendsto (fun i => 1-(w i:ℝ)*C) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=l)).sub (hw.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun i => (interval_mass _ _ _ _ _ _).2)
  filter_upwards [hw.eventually_le_const k.he] with i hi
  have hc : cap (varied k (w i)) (Fintype.card S) ≤ L := add_le_add le_rfl hi
  have hb : 1 - mass R s r (varied k (w i)) E x ≤ (w i:ℝ) * C :=
    linear (k:=varied k (w i)) hg r E hc x ha
  linarith

end RenewableSelfRevision.GraphAudit
