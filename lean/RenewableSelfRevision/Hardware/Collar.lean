import RenewableSelfRevision.Hardware.Patterns
import Mathlib.Combinatorics.SimpleGraph.Metric

open Set Real SimpleGraph Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

variable {V : Type*} {G : SimpleGraph V} {i o : V}

def isolated : {i o : V} → G.Walk i o → Prop
  | _,_,.nil => True
  | _,_,@Walk.cons _ _ i j _ _ p =>
      (∀ z ∈ p.support, G.Adj i z → z = j) ∧ isolated p

def short (p : G.Walk i o) := ∀ q : G.Walk i o, p.length ≤ q.length

theorem simple {p : G.Walk i o} (h : short p) : isolated p ∧ p.support.Nodup := by
  induction p with
  | nil => simp [isolated]
  | @cons i j o hij p ih =>
    have he : short p := by
      intro q
      simpa using h (.cons hij q)
    refine ⟨⟨?_,(ih he).1⟩,?_⟩
    · intro z hz ha
      obtain ⟨q,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
      have hh := h (.cons ha r)
      simp only [Walk.length_cons,Walk.length_append] at hh
      exact (Walk.eq_of_length_eq_zero (p:=q) (by omega)).symm
    rw [Walk.support_cons,List.nodup_cons]
    refine ⟨fun hz => ?_,(ih he).2⟩
    obtain ⟨q,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
    have hh := h r
    simp only [Walk.length_cons,Walk.length_append] at hh
    omega

/-- The recess does not participate in magnetic contacts. -/
structure Collar (V : Type*) where
  graph : SimpleGraph V
  outer : V
  port : V
  recess : V
  baffle : ∀ p : graph.Walk outer port, recess ∉ p.support
  separate : outer ≠ port
  sites : Finset V
  contains : ∀ p : graph.Walk outer port, ∀ v ∈ p.support, v ∈ sites
  spare : recess ∈ sites
  edge : outer ∈ sites
  aperture : port ∈ sites

inductive Need | blind | arrest | signal | renew

def grains (d : ℕ) : Need → ℕ
  | .blind => 1
  | .arrest => 2
  | .signal => d+1
  | .renew => d+2

namespace Collar
variable (C : Collar V)

def gap (d : ℕ) := ∀ p : C.graph.Walk C.outer C.port, d ≤ p.length

def link (S : Finset V) :=
  ∃ p : C.graph.Walk C.outer C.port, ∀ v ∈ p.support, v ∈ S

def permits (S : Finset V) : Need → Prop
  | .blind => C.port ∈ S
  | .arrest => C.port ∈ S ∧ C.outer ∈ S
  | .signal => C.link S
  | .renew => C.link S ∧ C.recess ∈ S

theorem stations {d : ℕ} (h : C.gap d) (p : C.graph.Walk C.outer C.port) :
    d+1 ≤ p.support.toFinset.card := by
  let q := p.toPath
  have he : q.val.support.toFinset ⊆ p.support.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (p.support_toPath_subset (List.mem_toFinset.mp hv))
  apply le_trans _ (card_le_card he)
  rw [List.toFinset_card_of_nodup q.nodup_support,Walk.length_support]
  exact Nat.add_le_add_right (h _) _

theorem count {d : ℕ} (h : C.gap d) {S : Finset V} (e : Need) (he : C.permits S e) :
    grains d e ≤ S.card := by
  cases e with
  | blind => exact Finset.card_pos.mpr ⟨_,he⟩
  | arrest =>
    obtain ⟨hs,ho⟩ := he
    simpa [C.separate,grains] using card_le_card (show {C.outer,C.port} ⊆ S by
      exact Finset.insert_subset ho (Finset.singleton_subset_iff.mpr hs))
  | signal =>
    obtain ⟨p,hp⟩ := he
    exact (C.stations h p).trans (card_le_card fun _ hv => hp _ (List.mem_toFinset.mp hv))
  | renew =>
    obtain ⟨⟨p,hp⟩,hr⟩ := he
    have hv : insert C.recess p.support.toFinset ⊆ S :=
      Finset.insert_subset hr (fun _ hw => hp _ (List.mem_toFinset.mp hw))
    apply le_trans _ (card_le_card hv)
    rw [card_insert_of_notMem (by simpa using C.baffle p)]
    exact Nat.add_le_add_right (C.stations h p) 1

def sitesFor (p : C.graph.Walk C.outer C.port) : Need → Finset V
  | .blind => {C.port}
  | .arrest => {C.outer,C.port}
  | .signal => p.support.toFinset
  | .renew => insert C.recess p.support.toFinset

theorem enough {d : ℕ} (h : C.gap d) (p : C.graph.Walk C.outer C.port)
    (hp : p.length = d) (e : Need) :
    isolated p ∧ C.sitesFor p e ⊆ C.sites ∧ (C.sitesFor p e).card = grains d e ∧
      C.permits (C.sitesFor p e) e := by
  obtain ⟨hi,hn⟩ := simple (p:=p) (fun q => hp.symm ▸ h q)
  have he : p.support.toFinset ⊆ C.sites :=
    fun v hv => C.contains p _ (List.mem_toFinset.mp hv)
  have hh : p.support.toFinset.card = d+1 := by
    rw [List.toFinset_card_of_nodup hn,Walk.length_support,hp]
  refine ⟨hi,?_⟩
  cases e with
  | blind => simp [sitesFor,permits,grains,C.aperture]
  | arrest =>
    refine ⟨Finset.insert_subset C.edge (Finset.singleton_subset_iff.mpr C.aperture),?_⟩
    simp [sitesFor,grains,permits,C.separate]
  | signal => exact ⟨he,hh,p,fun v hv => List.mem_toFinset.mpr hv⟩
  | renew =>
    refine ⟨Finset.insert_subset C.spare he,?_,⟨p,fun v hv =>
      mem_insert_of_mem (List.mem_toFinset.mpr hv)⟩,mem_insert_self ..⟩
    rw [sitesFor,card_insert_of_notMem (by simpa using C.baffle p),hh,grains]

end Collar
end RenewableSelfRevision.Hardware.Bearing
