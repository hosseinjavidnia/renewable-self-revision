import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Zorn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! S12.12–14 and .16. The admissibility, geometry, resident and
engagement guards are fixed inputs. Passing need not be monotone. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Atlas
open Set

variable {V U I : Type*}

structure Survey (V I : Type*) where
  gate : Set V → Prop
  measured : Set V → I → ℝ
  threshold : I → ℝ
  tol : I → ℝ
  baseline : I → Prop

namespace Survey
variable (P : Survey V I)

def intact := ∀ i, P.baseline i → P.threshold i ≤ P.measured univ i
def passes := {A | P.gate A ∧ P.intact ∧
  (∀ i, P.baseline i → P.threshold i ≤ P.measured A i) ∧
  (∀ i, |P.measured A i - P.measured univ i| ≤ P.tol i)}
def anchor (s : V) (κ : ℝ) :=
  ∃ i, κ < |P.measured {s}ᶜ i - P.measured univ i|

theorem fails {A : Set V} {i : I} (h : P.measured A i = 0)
    (ht : P.tol i < P.measured univ i) : A ∉ P.passes := by
  intro hp
  have he := hp.2.2.2 i
  rw [h,zero_sub,abs_neg] at he
  exact ht.not_ge ((le_abs_self _).trans he)

end Survey

def minima (F : Set (Set V)) := {A | Minimal (· ∈ F) A}
def covers (F : Set (Set V)) := ∀ A ∈ F, ∃ B ∈ minima F, B ⊆ A
def pair (F : Set (Set V)) := ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ⊆ A ∩ B

variable {F : Set (Set V)} {A B : Set V}

theorem finite [Finite V] (F : Set (Set V)) : covers F := by
  intro A h
  have hf : (F ∩ 𝒫 A).Finite := (A.toFinite.powerset).subset inter_subset_right
  obtain ⟨B,hB⟩ := hf.exists_minimal ⟨A,h,Subset.rfl⟩
  refine ⟨B,⟨hB.1.1,?_⟩,hB.1.2⟩
  exact fun _ h h' => hB.2 ⟨h,Subset.trans h' hB.1.2⟩ h'

theorem present (h : covers F) (hn : F.Nonempty) : (minima F).Nonempty := by
  obtain ⟨A,ha⟩ := hn
  obtain ⟨B,hb,_⟩ := h A ha
  exact ⟨B,hb⟩

theorem antichain (ha : A ∈ minima F) (hb : B ∈ minima F) (h : A ⊆ B) : A = B :=
  Minimal.eq_of_le hb ha.1 h

theorem common (h : covers F) :
    (∃! A, A ∈ minima F) ↔ ⋂₀ F ∈ F := by
  constructor
  · rintro ⟨A,hA,hU⟩
    have hl : A ⊆ ⋂₀ F := by
      apply subset_sInter
      intro B hB
      obtain ⟨C,hC,hCB⟩ := h B hB
      rwa [← hU C hC]
    rw [Subset.antisymm (sInter_subset_of_mem hA.1) hl]
    exact hA.1
  · intro hm
    have hw : ⋂₀ F ∈ minima F := ⟨hm,fun _ h _ => sInter_subset_of_mem h⟩
    exact ⟨_,hw,fun _ ha => (antichain hw ha (sInter_subset_of_mem ha.1)).symm⟩

theorem pairwise (h : covers F) (hn : F.Nonempty) :
    (∃! A, A ∈ minima F) ↔ pair F := by
  constructor
  · intro hu A ha B hb
    exact ⟨_,(common h).mp hu,subset_inter (sInter_subset_of_mem ha) (sInter_subset_of_mem hb)⟩
  intro hp
  obtain ⟨A,ha⟩ := present h hn
  refine ⟨A,ha,fun B hb => ?_⟩
  obtain ⟨C,hC,hc⟩ := hp A ha.1 B hb.1
  exact (Minimal.eq_of_le hb hC (hc.trans inter_subset_right)).symm.trans
    (Minimal.eq_of_le ha hC (hc.trans inter_subset_left))

theorem essential (h : covers F) : ⋂₀ minima F = ⋂₀ F := by
  apply Subset.antisymm
  · apply subset_sInter
    intro A ha
    obtain ⟨B,hb,h'⟩ := h A ha
    exact (sInter_subset_of_mem hb).trans h'
  exact subset_sInter (fun _ h => sInter_subset_of_mem h.1)

theorem transport {G : Set (Set U)} (e : V ≃ U) (h : ∀ A, A ∈ F ↔ e '' A ∈ G) :
    A ∈ minima F ↔ e '' A ∈ minima G := by
  constructor
  · intro ha
    refine ⟨(h _).mp ha.1,?_⟩
    intro B hb hB
    obtain ⟨C,rfl⟩ := (Set.image_surjective.mpr e.surjective) B
    exact (image_subset_image_iff e.injective).mpr
      (ha.2 ((h _).mpr hb) ((image_subset_image_iff e.injective).mp hB))
  intro ha
  exact ⟨(h _).mpr ha.1,fun _ hb hB =>
    (image_subset_image_iff e.injective).mp
    (ha.2 ((h _).mp hb) ((image_subset_image_iff e.injective).mpr hB))⟩

theorem union_transport {G : Set (Set U)} (e : V ≃ U) (h : ∀ A, A ∈ F ↔ e '' A ∈ G)
    (x : V) : x ∈ ⋃₀ minima F ↔ e x ∈ ⋃₀ minima G := by
  constructor
  · rintro ⟨A,ha,hx⟩
    exact ⟨_,(transport e h).mp ha,mem_image_of_mem e hx⟩
  rintro ⟨B,hb,hx⟩
  obtain ⟨C,rfl⟩ := (Set.image_surjective.mpr e.surjective) B
  exact ⟨C,(transport e h).mpr hb,(e.injective.mem_set_image).mp hx⟩

theorem twins {Y : Type*} (σ : Y → Y) {left right : Y} (h : left ≠ right)
    (hl : σ left = right) (hr : σ right = left) (x : Y) (hx : x = left ∨ x = right) :
    σ x ≠ x := by
  rcases hx with rfl|rfl
  · rw [hl]; exact h.symm
  · rw [hr]; exact h

end RenewableSelfRevision.HistoricalCore.Atlas
