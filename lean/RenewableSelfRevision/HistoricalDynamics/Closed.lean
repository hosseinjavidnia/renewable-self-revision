import RenewableSelfRevision.Counting.Recur
import RenewableSelfRevision.HistoricalDynamics.Entrance

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Closed
open Finset Counting
open scoped Classical
variable {S : Type} [Fintype S] {P : S → S → ℝ} {C D : Set S}

theorem reachable (hs : ∀ i, ∑ j, P i j = 1) (x : S) :
    ∃ C : Set S, Class P C ∧ ∃ y ∈ C, follows P x y := by
  obtain ⟨y,hy,hr⟩ := bottom (x := x) P
  refine ⟨{z | follows P y z}, ⟨?_,?_,y,.refl⟩,y,.refl,hy⟩
  · intro i hi
    exact ⟨hs i,fun _ e => Relation.ReflTransGen.tail hi e⟩
  · exact fun i hi _ hj => Relation.ReflTransGen.trans (hr i hi) hj

theorem separate (hC : Class P C) (hD : Class P D) (hne : C ≠ D) : Disjoint C D := by
  rw [Set.disjoint_left]
  intro x hx hx'
  refine hne (Set.Subset.antisymm ?_ ?_)
  · intro i hi
    exact stays hD.closed hx' (hC.linked x hx i hi)
  · intro i hi
    exact stays hC.closed hx (hD.linked x hx' i hi)

theorem conditional {ι : Type*} (L M : Finset ι) (h : M ⊆ L)
    (w : ι → ℝ) (hw : ∀ i ∈ L, 0 ≤ w i) (hp : 0 < ∑ i ∈ L, w i) :
    (∑ i ∈ M, w i) / (∑ i ∈ L, w i) = 1 ↔ ∀ i ∈ L, 0 < w i → i ∈ M := by
  rw [div_eq_one_iff_eq hp.ne']
  constructor
  · intro he i hi hi'
    by_contra hn
    have hu := sum_le_sum_of_subset_of_nonneg (f := w) (insert_subset hi h)
      (fun j hj _ => hw j hj)
    rw [sum_insert hn,he] at hu
    linarith
  intro hd
  refine sum_subset h (fun i hi hn => ?_)
  exact (hw i hi).eq_of_not_lt (fun hh => hn (hd i hi hh)) |>.symm

end RenewableSelfRevision.HistoricalDynamics.Closed
