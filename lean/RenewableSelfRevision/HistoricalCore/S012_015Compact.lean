import RenewableSelfRevision.HistoricalCore.S012_012_014
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Continuum extension after S12.15. Hausdorff closedness is expressed
in the metric on nonempty compact sets, with no countability of chains. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Atlas
open Set Metric

variable {V : Type*} [MetricSpace V] [CompactSpace V] {F : Set (Set V)}

def sealed (F : Set (Set V)) :=
  ∀ C : Set V, C.Nonempty → IsCompact C →
    (∀ ε : ℝ, 0 < ε → ∃ A ∈ F, hausdorffDist A C < ε) → C ∈ F

theorem near {c : Set (Set V)} (n : c.Nonempty) (t : IsChain (· ⊆ ·) c)
    (k : ∀ A ∈ c, IsCompact A) {ε : ℝ} (he : 0 < ε) :
    ∃ B ∈ c, ∀ x ∈ B, infDist x (⋂₀ c) < ε := by
  letI : Nonempty c := n.to_subtype
  let far := {x : V | ε ≤ infDist x (⋂₀ c)}
  have cf : IsClosed far := isClosed_le continuous_const (continuous_infDist_pt _)
  let Y : c → Set V := fun i => i.1 ∩ far
  have d : Directed (· ⊇ ·) Y := by
    intro i j
    rcases t.total i.2 j.2 with h|h
    · exact ⟨i,Subset.rfl,inter_subset_inter_left _ h⟩
    · exact ⟨j,inter_subset_inter_left _ h,Subset.rfl⟩
  have cl (i : c) : IsClosed (Y i) := (k i.1 i.2).isClosed.inter cf
  by_contra! h
  have ne (i : c) : (Y i).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := h i.1 i.2
    exact ⟨x,hx,hx'⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Y d ne (fun i => (cl i).isCompact) cl
  have hm : x ∈ ⋂₀ c := mem_sInter.mpr (fun A hA => (mem_iInter.mp hx ⟨A,hA⟩).1)
  obtain ⟨A,hA⟩ := n
  have hfar : ε ≤ infDist x (⋂₀ c) := (mem_iInter.mp hx ⟨A,hA⟩).2
  rw [infDist_zero_of_mem hm] at hfar
  exact he.not_ge hfar

theorem continuum {s : V} (h : ∀ A ∈ F, s ∈ A ∧ IsCompact A)
    (hc : sealed F) : covers F := by
  intro A hA
  suffices hh : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ B ∈ F, ∀ X ∈ c, B ⊆ X by
    obtain ⟨B,hb,hm⟩ := zorn_superset_nonempty F hh A hA
    exact ⟨B,hm,hb⟩
  intro c hsub ht hn
  have k (X : Set V) (hx : X ∈ c) := (h X (hsub hx)).2
  have mem : s ∈ ⋂₀ c := mem_sInter.mpr (fun X hx => (h X (hsub hx)).1)
  refine ⟨⋂₀ c,hc _ ⟨s,mem⟩ (isClosed_sInter (fun X hx => (k X hx).isClosed)).isCompact ?_,
    fun _ hx => sInter_subset_of_mem hx⟩
  intro ε he
  obtain ⟨B,hb,hb'⟩ := near hn ht k (half_pos he)
  refine ⟨B,hsub hb,lt_of_le_of_lt (hausdorffDist_le_of_infDist (half_pos he).le
    (fun x hx => (hb' x hx).le) ?_) (half_lt_self he)⟩
  intro x hx
  rw [infDist_zero_of_mem (sInter_subset_of_mem hb hx)]
  exact (half_pos he).le

def intervals := {A : Set ℝ | ∃ t ∈ Ioc (0:ℝ) 1, A = Icc 0 t}

theorem noMinimum : intervals.Nonempty ∧ minima intervals = ∅ := by
  refine ⟨⟨_,1,right_mem_Ioc.mpr zero_lt_one,rfl⟩,eq_empty_of_forall_notMem ?_⟩
  intro A ha
  obtain ⟨t,ht,rfl⟩ := ha.1
  have hb : Icc 0 (t/2) ∈ intervals :=
    ⟨_,⟨half_pos ht.1,(half_lt_self ht.1).le.trans ht.2⟩,rfl⟩
  have hs : Icc 0 t ⊆ Icc 0 (t/2) :=
    ha.2 hb (Icc_subset_Icc_right (half_lt_self ht.1).le)
  exact (half_lt_self ht.1).not_ge (hs (right_mem_Icc.mpr ht.1.le)).2

end RenewableSelfRevision.HistoricalCore.Atlas
