import RenewableSelfRevision.Supply.DiagonalPole

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical PowerSeries
variable {S : Type*}

def cross (K : Matrix S S ℝ) (i j : S) :=
  j ∉ component K i ∧ ∃ a ∈ component K i, 0 < K a j

variable [Fintype S] {K : Matrix S S ℝ} {i j : S} {k d : ℕ} {R : ℝ}

/-- Count only components with root R. Each transition leaves a whole SCC. -/
inductive Itinerary (K : Matrix S S ℝ) (R : ℝ) : S → ℕ → Prop where
  | last (i) : Itinerary K R i (top K R i)
  | link {i j n} : cross K i j → Itinerary K R j n → Itinerary K R i (top K R i + n)

omit [Fintype S] in
theorem cross.reaches (h : cross K i j) : reach K i j := by
  obtain ⟨_,a,ha,hh⟩ := h
  exact ha.1.tail hh

theorem top_eq (h : j ∈ component K i) : top K R j = top K R i := by
  simp [top,root_eq h]

theorem top_bound (K : Matrix S S ℝ) (R : ℝ) (i : S) : top K R i ≤ 1 := by
  unfold top
  split <;> simp

theorem Itinerary.length_bound (h : Itinerary K R i k) : k ≤ height K i := by
  induction h with
  | last a => exact (top_bound K R a).trans (height_pos K a)
  | @link a b n hab _ ih =>
    have hh := height_lt hab.reaches hab.1
    have := top_bound K R a
    omega

theorem Itinerary.move (h : Itinerary K R i k) (hj : j ∈ component K i) :
    Itinerary K R j k := by
  cases h with
  | last => rw [←top_eq hj]; exact .last _
  | @link _ a n ha h =>
    rw [←top_eq hj]
    exact .link (by simpa only [cross,component_eq hj] using ha) h

def depth (K : Matrix S S ℝ) (R : ℝ) (i : S) :=
  sSup {n | Itinerary K R i n}

theorem depth_spec (K : Matrix S S ℝ) (R : ℝ) (i : S) :
    IsGreatest {n | Itinerary K R i n} (depth K R i) := by
  have hn : {n | Itinerary K R i n}.Nonempty := ⟨_,.last i⟩
  have hb : BddAbove {n | Itinerary K R i n} := ⟨height K i,fun _ h => Itinerary.length_bound h⟩
  exact ⟨Nat.sSup_mem hn hb,fun _ h => le_csSup hb h⟩

theorem depth_eq (h : j ∈ component K i) : depth K R j = depth K R i :=
  le_antisymm ((depth_spec K R i).2 (Itinerary.move (depth_spec K R j).1 (member_symm h)))
    ((depth_spec K R j).2 (Itinerary.move (depth_spec K R i).1 h))

def tailDepth (K : Matrix S S ℝ) (R : ℝ) (i : S) := depth K R i - top K R i

theorem depth_split (K : Matrix S S ℝ) (R : ℝ) (i : S) :
    top K R i + tailDepth K R i = depth K R i :=
  Nat.add_sub_of_le ((depth_spec K R i).2 (.last i))

theorem cross.le (h : cross K i j) : depth K R j ≤ tailDepth K R i := by
  have hh : top K R i + depth K R j ≤ depth K R i :=
    (depth_spec K R i).2 (.link h ((depth_spec K R j).1))
  unfold tailDepth
  omega

theorem exit_depth (h : 0 < tailDepth K R i) :
    ∃ j, cross K i j ∧ depth K R j = tailDepth K R i := by
  have hu : ∀ k, Itinerary K R i k → 0 < k - top K R i →
      ∃ j, cross K i j ∧ k - top K R i ≤ depth K R j := by
    intro k hk hh
    cases hk with
    | last => omega
    | @link _ a n ha h' =>
      rw [Nat.add_sub_cancel_left]
      exact ⟨a,ha,(depth_spec K R a).2 h'⟩
  obtain ⟨j,hj,hk⟩ := hu _ (depth_spec K R i).1 h
  exact ⟨j,hj,le_antisymm hj.le hk⟩

theorem depth_path (h : reach K i j) : depth K R j ≤ depth K R i := by
  induction h with
  | refl => exact le_rfl
  | @tail a b _ hab ih =>
    by_cases h : b ∈ component K a
    · rwa [depth_eq h]
    have hc : cross K a b := ⟨h,a,self_mem K a,hab⟩
    exact hc.le.trans ((Nat.sub_le _ _).trans ih)

end RenewableSelfRevision.Supply
