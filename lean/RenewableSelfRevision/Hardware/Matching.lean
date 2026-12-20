import RenewableSelfRevision.Hardware.Support

open Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- Edges indexed without self loops. The two orientations of a given
edge are assigned distinct channel slots below. -/
structure Compatibility (V E : Type*) where
  l : E → V
  r : E → V
  diff : ∀ i, l i ≠ r i

namespace Compatibility

variable {V E : Type*} (G : Compatibility V E)

def ends (i : E) := ({G.l i, G.r i} : Set V)

def matching (s : Finset E) := (s : Set E).PairwiseDisjoint G.ends

variable [Fintype E] {d : ℕ}

def incident (v : V) := univ.filter (fun i => v ∈ G.ends i)
def degree (d : ℕ) := ∀ v, (G.incident v).card ≤ d

theorem size [Fintype V] (h : G.degree d) : 2*Fintype.card E ≤ Fintype.card V*d := by
  have he (v : V) : (G.incident v).card = ∑ i, if v ∈ G.ends i then 1 else 0 := by
    rw [incident,sum_boole]; rfl
  have hv (i : E) : ∑ v : V, (if v ∈ G.ends i then 1 else 0 : ℕ) = 2 := by
    rw [sum_boole]
    have hh : univ.filter (fun v => v ∈ G.ends i) = {G.l i,G.r i} := by ext;simp [ends]
    rw [hh]
    simp [G.diff i]
  have hs := sum_le_sum (s := univ) (fun v _ => h v)
  simp_rw [he] at hs
  rw [sum_comm] at hs
  simpa [hv,mul_comm] using hs

def neighbours (e : E) := (G.incident (G.l e)).erase e ∪ (G.incident (G.r e)).erase e

theorem touch {e f : E} (h : e ≠ f) (ht : ¬Disjoint (G.ends e) (G.ends f)) :
    f ∈ G.neighbours e := by
  obtain ⟨v,hv,hv'⟩ := Set.not_disjoint_iff.mp ht
  simp only [ends, Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl <;> simp [neighbours,incident,h.symm,hv']

theorem near (hd : 0 < d) (h : G.degree d) (e : E) : (G.neighbours e).card < 2*d-1 := by
  refine lt_of_le_of_lt (card_union_le ..) ?_
  rw [card_erase_of_mem (by simp [incident,ends]),card_erase_of_mem (by simp [incident,ends])]
  have hl := h (G.l e)
  have hr := h (G.r e)
  omega

theorem colors (hd : 0 < d) (h : G.degree d) (s : Finset E) :
    ∃ c : E → Fin (2*d-1), ∀ e ∈ s, ∀ f ∈ s, e ≠ f → c e = c f →
      Disjoint (G.ends e) (G.ends f) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,by omega⟩,by simp⟩
  | @insert e s he ih =>
    obtain ⟨c,hc⟩ := ih
    have hh : ((G.neighbours e).image c).card < (univ : Finset (Fin (2*d-1))).card := by
      rw [card_univ,Fintype.card_fin];exact card_image_le.trans_lt (G.near hd h e)
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hh
    have hp (f : E) (hf : f ∈ s) (hcf : k = c f) : Disjoint (G.ends e) (G.ends f) := by
      by_contra hb
      exact hk (mem_image.mpr ⟨f,G.touch (by rintro rfl;contradiction) hb,hcf.symm⟩)
    refine ⟨Function.update c e k,?_⟩
    intro i hi j hj hij hu
    rcases mem_insert.mp hi with rfl|hi'
    · have hje := (mem_insert.mp hj).resolve_left hij.symm
      exact hp j hje (by simpa [Function.update,hij.symm] using hu)
    have hie : i ≠ e := by rintro rfl;contradiction
    rcases mem_insert.mp hj with rfl|hj'
    · exact (hp i hi' (by simpa [Function.update,hie] using hu.symm)).symm
    have hje : j ≠ e := by rintro rfl; contradiction
    exact hc i hi' j hj' hij (by simpa [Function.update,hie,hje] using hu)

theorem weighted (hd : 0 < d) (h : G.degree d) (w : E → ℝ) :
    ∃ s, G.matching s ∧ (∑ i, w i)/((2*d-1:ℕ):ℝ) ≤ ∑ i ∈ s, w i := by
  obtain ⟨c,hc⟩ := G.colors hd h univ
  have hz : 0 < 2*d-1 := by omega
  letI : Nonempty (Fin (2*d-1)) := ⟨⟨0,hz⟩⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ
    (fun j => ∑ i with c i = j, w i) univ_nonempty
  refine ⟨univ.filter (fun i => c i = j),?_,?_⟩
  · intro e he f hf hne
    exact hc e (mem_univ _) f (mem_univ _) hne
      ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  rw [div_le_iff₀ (by exact_mod_cast hz)]
  have he := sum_le_sum (s := univ) hj
  rw [sum_fiberwise,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at he
  exact he

end Compatibility
end RenewableSelfRevision.Hardware

