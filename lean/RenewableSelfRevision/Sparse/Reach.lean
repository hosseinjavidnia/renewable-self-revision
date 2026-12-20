import RenewableSelfRevision.Perron.Matrix
import Mathlib.Data.Set.Card

/-! Strong components of a finite nonnegative kernel. A vertex counts
as reachable from itself even when it has no outgoing edge. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Relation Finset
open scoped Classical
variable {S : Type*} (K : Matrix S S ℝ)

def NN := ∀ i j, 0 ≤ K i j
def edge (i j : S) := 0 < K i j
abbrev reach := ReflTransGen (edge K)
def component (i : S) := {j | reach K i j ∧ reach K j i}
def block (C : Set S) := K.submatrix (fun i : C => i.val) (fun i : C => i.val)
def active (u : S → ℝ) (i : S) := ∃ j, 0 < u j ∧ reach K j i
def height (i : S) := {j | reach K i j}.ncard

variable {K} {i j k o : S}

theorem self_mem (K : Matrix S S ℝ) (i : S) : i ∈ component K i := ⟨.refl,.refl⟩

theorem member_symm (h : j ∈ component K i) : i ∈ component K j := ⟨h.2,h.1⟩

theorem member_trans (h : j ∈ component K i) (h' : k ∈ component K j) :
    k ∈ component K i := ⟨h.1.trans h'.1,h'.2.trans h.2⟩

theorem component_eq (h : j ∈ component K i) : component K j = component K i :=
  Set.ext fun _ => ⟨member_trans h,member_trans (member_symm h)⟩

theorem component_reach (hi : i ∈ component K o) (hj : j ∈ component K o) :
    reach K i j := hi.2.trans hj.1

theorem inside (h : reach K i j) (hi : i ∈ component K o) (hj : j ∈ component K o) :
    reach (block K (component K o)) ⟨i,hi⟩ ⟨j,hj⟩ := by
  induction h with
  | refl => exact .refl
  | @tail j k hij hjk ih =>
    have hj' : j ∈ component K o := ⟨hi.1.trans hij,.head hjk hj.2⟩
    exact (ih hj').tail hjk

theorem irreducible (K : Matrix S S ℝ) (o : S) (i j : component K o) :
    reach (block K (component K o)) i j :=
  inside (component_reach i.property j.property) i.property j.property

theorem active_next {u : S → ℝ} (hi : active K u i) (hij : reach K i j) : active K u j := by
  obtain ⟨k,hk,h⟩ := hi
  exact ⟨k,hk,h.trans hij⟩

theorem height_eq (h : j ∈ component K i) : height K j = height K i := by
  have he : {k | reach K j k} = {k | reach K i k} :=
    Set.ext fun _ => ⟨fun h' => h.1.trans h',fun h' => h.2.trans h'⟩
  rw [height,height,he]

theorem height_pos [Finite S] (K : Matrix S S ℝ) (i : S) : 0 < height K i :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,.refl⟩

theorem height_le [Fintype S] (K : Matrix S S ℝ) (i : S) : height K i ≤ Fintype.card S := by
  rw [← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

theorem height_lt [Finite S] (h : reach K i j) (hn : j ∉ component K i) :
    height K j < height K i :=
  Set.ncard_lt_ncard ⟨fun _ h' => h.trans h',fun h' => hn ⟨h,h' (show i ∈ {k | reach K i k} from
    ReflTransGen.refl)⟩⟩

theorem block_live (h : ∃ i j, edge K i j) (hr : ∀ i j, reach K i j) (i : S) :
    ∃ j, edge K i j := by
  obtain ⟨x,y,hxy⟩ := h
  rcases (hr i x).cases_head with rfl|⟨j,hj,_⟩
  · exact ⟨y,hxy⟩
  · exact ⟨j,hj⟩

end RenewableSelfRevision.Sparse
