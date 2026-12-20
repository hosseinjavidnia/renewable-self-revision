import RenewableSelfRevision.HistoricalCore.S012_007_010
import RenewableSelfRevision.Renewal.Series

/-! S12.7. The graph of demands is external to the graph of paid
recovery. Compress variable-length words into positive-demand blocks
before invoking the existing marked-cycle criterion. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Test.Scope
open RenewableSelfRevision.Renewal
open scoped Classical

variable {S A : Type*} {D : Test S A} {Z : Type} (G : D.Scope Z)
    (c : A → ℕ)

def block (i j : Z) : ℝ :=
  if ∃ w, G.Word i w j ∧ 0 < (w.map c).sum then 1 else 0

def starts (i j : Z) : ℝ := if j = i then 1 else 0

theorem append {i j k : Z} {u w : List A} (h : G.Word i u j)
    (h' : G.Word j w k) : G.Word i (u ++ w) k := by
  induction h with
  | nil => exact h'
  | cons hx _ ih => exact .cons hx (ih h')

theorem split {i j : Z} {w : List A} (h : G.Word i w j)
    (hc : ∀ a, c a ≤ 1) (hn : 0 < (w.map c).sum) :
    ∃ k u v, G.Word i u k ∧ G.Word k v j ∧
      (u.map c).sum = 1 ∧ (w.map c).sum = (v.map c).sum + 1 := by
  induction h with
  | nil => simp at hn
  | @cons i j k a w h hw ih =>
    rw [List.map_cons,List.sum_cons] at hn ⊢
    by_cases h0 : c a = 0
    · obtain ⟨z,u,v,hu,hv,he,hf⟩ := ih (by omega)
      exact ⟨z,a::u,v,.cons h hu,hv,by simp [h0,he],by omega⟩
    have h1 : c a = 1 := by have := hc a; omega
    exact ⟨j,[a],w,.cons h .nil,hw,by simp [h1],by omega⟩

theorem positive (i j : Z) : 0 < G.block c i j ↔ ∃ w, G.Word i w j ∧ 0 < (w.map c).sum :=
  by unfold block;split <;> simp_all

theorem nn (i j : Z) : 0 ≤ G.block c i j := by unfold block; split <;> simp

variable [Fintype Z]

theorem packed (hc : ∀ a, c a ≤ 1) (n : ℕ) (i : Z) :
    0 < tailWeight (G.block c) n i ↔ ∃ j w, G.Word i w j ∧ n ≤ (w.map c).sum := by
  induction n generalizing i with
  | zero =>
    exact ⟨fun _ => ⟨i,[],.nil,le_rfl⟩,fun _ => zero_lt_one⟩
  | succ n ih =>
    rw [tail_step (G.nn c)]
    constructor
    · rintro ⟨j,hb,hw⟩
      obtain ⟨u,hu,hu'⟩ := (G.positive c _ _).mp hb
      obtain ⟨k,v,hv,hv'⟩ := (ih j).mp hw
      exact ⟨k,_,G.append hu hv,by rw [List.map_append,List.sum_append];omega⟩
    rintro ⟨j,w,hw,hw'⟩
    obtain ⟨k,u,v,hu,hv,hu',hv'⟩ := G.split c hw hc (by omega)
    exact ⟨k,(G.positive c _ _).mpr ⟨_,hu,by omega⟩,(ih k).mpr ⟨_,_,hv,by omega⟩⟩

theorem demands (hc : ∀ a, c a ≤ 1) (i : Z) :
    (∀ n, ∃ j w, G.Word i w j ∧ n ≤ (w.map c).sum) ↔
      accessibleCycle (starts i) (G.block c) := by
  have hi : ∀ j, 0 ≤ starts i j := by intro j;unfold starts;split <;> simp
  rw [← arbitrarily_many_iff_cycle hi (G.nn c)]
  apply forall_congr'
  intro n
  rw [←G.packed c hc]
  rw [mass,Finset.sum_eq_single i]
  · simp [starts]
  · intro j _ hj; simp [starts,hj]
  simp

end RenewableSelfRevision.HistoricalCore.Test.Scope
