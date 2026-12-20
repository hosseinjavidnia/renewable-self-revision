import RenewableSelfRevision.HistoricalTransitionAudit.Lifetime
import RenewableSelfRevision.HistoricalTransitionAudit.Funding

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Traffic
open HistoricalDynamics Filter Topology
open scoped Classical

variable {S Z : Type*} [Fintype S] (N : Network S Unit) (d : S → Z → Option S)

def AllLive : ℕ → S → Prop
  | 0,_ => True
  | n+1,i => ∀ z, ∃ j,d i z=some j ∧ AllLive n j

structure Full : Prop where
  noLeak : ∀ i,(∑ j,N.P i () j)=1 ↔ ∀ z,∃ j,d i z=some j
  support : ∀ i j, 0<N.P i () j ↔ ∃ z,d i z=some j

theorem finiteTest (h : Full N d) (i : S) (n : ℕ) :
    i∈N.K n ↔ AllLive d n i := by
  induction n generalizing i with
  | zero => simp [N.Kmem,Network.V,AllLive]
  | succ n ih =>
    rw [N.Knext,AllLive]
    constructor
    · rintro ⟨⟨⟩,ht,hp⟩ z
      obtain ⟨j,hj⟩ := (h.noLeak i).mp ht z
      exact ⟨j,hj,(ih j).mp (hp j ((h.support i j).mpr ⟨z,hj⟩))⟩
    · intro hu
      refine ⟨(),(h.noLeak i).mpr ?_,?_⟩
      · intro z
        obtain ⟨j,hj,_⟩ := hu z
        exact ⟨j,hj⟩
      · intro j hj
        obtain ⟨z,hz⟩ := (h.support i j).mp hj
        obtain ⟨k,hk,hk'⟩ := hu z
        rw [hz] at hk
        exact (ih _).mpr ((Option.some.inj hk).symm ▸ hk')

theorem allWords (h : Full N d) (i : S) :
    N.v i=1 ↔ ∀ n,AllLive d n i := by
  simp_rw [←finiteTest N d h, Network.Kmem]
  constructor
  · intro he n
    exact le_antisymm (N.Vle _ _)
      (he ▸ (le_of_tendsto (N.limit i)
        ((eventually_ge_atTop n).mono fun _ h => N.Vanti i h)))
  intro hs
  exact (N.stabilized _).mpr ((N.Kmem _ _).mpr (hs _))

end RenewableSelfRevision.HistoricalTransitionAudit.Traffic
