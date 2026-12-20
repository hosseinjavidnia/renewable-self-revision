import RenewableSelfRevision.Sparse.Attain
import RenewableSelfRevision.Entry.Campaign

/-! Spectral form of the unrestricted-mark calculation. A component
must permit the paid entry, a usable terminal, and the specified residue. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Entry Finset Real Relation
open scoped Classical
variable {S E X : Type*} [Fintype E] [Fintype S] [NormedAddCommGroup X]
  (T : Ticket S E X) (M a : ℕ)

def usable (i : S) :=
  ∃ w, T.graph.valid T.start w ∧ 0 < T.terminal (T.graph.last T.start w) ∧
    Nat.ModEq M w.length a ∧ T.graph.visits T.start w i

theorem upper_ticket {x : E → ℝ} (h : T.allowed M a Set.univ x) :
    ∃ i, usable T M a i ∧ 0 < root (kernel T.graph) i ∧
      T.graph.entropy x ≤ log (root (kernel T.graph) i) := by
  obtain ⟨e,he,hp,hb⟩ := supported_bound T.graph h.1
  obtain ⟨w,hw,ht,hm,hv⟩ := h.2.1
  exact ⟨_,⟨w,hw,ht,hm,hv e he⟩,hp,hb⟩

theorem attain_ticket {i : S} (h : usable T M a i) (hp : 0 < root (kernel T.graph) i) :
    ∃ x, T.allowed M a Set.univ x ∧ T.graph.entropy x = log (root (kernel T.graph) i) := by
  obtain ⟨x,hx,he,hs⟩ := supported_flow T.graph i hp
  obtain ⟨w,hw,ht,hm,k,hk,hv⟩ := h
  exact ⟨x,⟨hx,⟨w,hw,ht,hm,fun e he => ⟨k,hk,hv.trans (hs e he)⟩⟩,Set.mem_univ _⟩,he⟩

section
variable {Ω : Type*} {S' E' : Ω → Type*} [∀ ω, Fintype (E' ω)] [∀ ω, Fintype (S' ω)]
  (P : Campaign S' E' X)

def candidates (M a : ℕ) : Set EReal :=
  {z | ∃ ω i, usable (P.ticket ω) M a i ∧ 0 < root (kernel (P.ticket ω).graph) i ∧
    z = ((log (root (kernel (P.ticket ω).graph) i) - P.beta ω : ℝ) : EReal)}

theorem unrestricted : P.best Set.univ M a = sSup (candidates P M a) := by
  unfold Campaign.best
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨ω,x,hx,rfl⟩ := (P.mem_scores _ _ _).mp hq
    obtain ⟨i,hi,hp,hb⟩ := upper_ticket _ _ _ hx
    exact le_sSup_of_le (show _ ∈ candidates P M a from ⟨ω,i,hi,hp,rfl⟩)
      (EReal.coe_le_coe_iff.mpr (sub_le_sub hb le_rfl))
  rintro _ ⟨ω,i,hi,hp,rfl⟩
  obtain ⟨x,hx,he⟩ := attain_ticket _ _ _ hi hp
  exact le_sSup ⟨_,(P.mem_scores _ _ _).mpr ⟨ω,x,hx,congrArg (· - P.beta ω) he⟩,rfl⟩

theorem unrestricted_empty (h : candidates P M a = ∅) : P.best Set.univ M a = ⊥ := by
  simp [unrestricted,h]

theorem unrestricted_greatest [Fintype Ω] (h : (candidates P M a).Nonempty) :
    IsGreatest (candidates P M a) (P.best Set.univ M a) := by
  rw [unrestricted]
  have hf : (candidates P M a).Finite := by
    refine (Set.finite_range (fun p : Σ ω, S' ω =>
      ((log (root (kernel (P.ticket p.1).graph) p.2) - P.beta p.1 : ℝ) : EReal))).subset ?_
    rintro _ ⟨ω,i,_,_,rfl⟩
    exact ⟨⟨ω,i⟩,rfl⟩
  have hn : hf.toFinset.Nonempty := by simpa using h
  obtain ⟨z,hz,hmax⟩ := exists_max_image _ id hn
  have hg : IsGreatest (candidates P M a) z := ⟨by simpa using hz,fun y hy => hmax y (by simpa using hy)⟩
  rwa [hg.csSup_eq]

end
end RenewableSelfRevision.Sparse
