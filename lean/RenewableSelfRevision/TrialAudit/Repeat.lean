import RenewableSelfRevision.TrialAudit.Refill
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical
open Finset
namespace Net
variable {S : Type} {g : Net S} {x y z : State S} {u v : List (Op S)}

variable [Fintype S]
theorem assemble (h : Capable g) (z : Bool) :
    ∃ u, Path g (startAt S z) u (g.armed z) ∧ u.length = Fintype.card S + g.capacity + 2 ∧
      amount switched u = 0 := by
  obtain ⟨v,hv,hl,hm⟩ := prepare h z
  have he := HistoricalFormation.expansion g.arcs g.start {g.start}
      (mem_singleton_self _) (h.span g.start)
  rw [Finset.card_singleton] at he
  obtain ⟨u,hu,hl',hm'⟩ := grow (g:=g) he z
  haveI : Nonempty S := ⟨g.start⟩
  have hp := Fintype.card_pos (α:=S)
  refine ⟨.openStart :: .close g.start :: (u++v),
    .next ⟨rfl,notMem_empty _,h.active⟩
      (.next ⟨by simp [move,startAt],mem_singleton_self _,h.shell⟩ (hu.append hv)),?_,?_⟩
  · rw [List.length_cons,List.length_cons,List.length_append];omega
  rw [switch_count,switch_count,amount_add,hm,hm'];rfl

theorem service (h : Capable g) (z : Bool) (i : S) :
    ∃ j, Path g (g.armed z) [.remove i,.grow j i] (g.armed z) := by
  obtain ⟨j,hj,hij⟩ := h.repair i
  refine ⟨j,.next (mem_univ _) (.next ⟨rfl,hj,notMem_erase _ _,hij⟩ ?_)⟩
  simp only [armed,steady,move,insert_erase (mem_univ _)]
  exact .endAt

theorem patch (h : Capable g) (z : Bool) :
    Path g (g.armed z) [.damage,.close g.start] (g.armed z) :=
  .next ⟨rfl,h.damage⟩ (.next ⟨by simp [move],mem_univ _,h.shell⟩ .endAt)

theorem shift (h : Capable g) (z : Bool) :
    ∃ i j k, g.switch i z ∧ g.arcs j i ∧ g.intake k ∧
      Path g (g.armed z)
        (.flip :: .invert i :: .grow j i :: List.replicate g.cost (.charge k))
        (g.armed (!z)) ∧
      0 < (g.move (g.move (g.armed z) .flip) (.invert i)).energy := by
  obtain ⟨i,hi⟩ := h.change z
  obtain ⟨j,hj,he⟩ := h.repair i
  obtain ⟨k,hk⟩ := h.intake
  refine ⟨i,j,k,hi,he,hk,.next trivial
    (.next ⟨mem_univ _,h.fits.le,z,rfl,hi⟩ (.next ⟨rfl,hj,notMem_erase _ _,he⟩ ?_)),
    Nat.sub_pos_of_lt h.fits⟩
  simp only [armed,steady,move,insert_erase (mem_univ _)]
  exact replenish h (!z) hk (Nat.sub_add_cancel h.fits.le)

theorem flipOnce (h : Capable g) (z : Bool) :
    ∃ u, Path g (g.armed z) u (g.armed (!z)) ∧ u.length = g.cost+3 ∧
      amount switched u = 1 ∧ amount input u = g.cost+1 ∧ amount g.loss u = g.cost+1 := by
  obtain ⟨i,j,k,_,_,_,hp,_⟩ := shift h z
  refine ⟨_,hp,by simp,?_,?_,?_⟩ <;>
    simp [amount,List.map_replicate,List.sum_replicate,switched,loss,input,Nat.add_comm]

theorem turns (h : Capable g) (z : Bool) (n : ℕ) :
    ∃ u, Path g (g.armed z) u (g.armed z) ∧ u.length = 2*n*(g.cost+3) ∧
        amount switched u = 2*n ∧ amount input u = 2*n*(g.cost+1) ∧
        amount g.loss u = 2*n*(g.cost+1) := by
  induction n with
  | zero => exact ⟨[],.endAt,by simp,by simp [amount],by simp [amount],by simp [amount]⟩
  | succ n ih =>
    obtain ⟨v,hv,hv1,hv2,hv3,hv4⟩ := ih
    obtain ⟨a,ha,ha1,ha2,ha3,ha4⟩ := flipOnce h z
    obtain ⟨b,hb,hb1,hb2,hb3,hb4⟩ := flipOnce h (!z)
    rw [Bool.not_not] at hb
    refine ⟨_,hv.append (ha.append hb),?_,?_,?_,?_⟩ <;>
      simp only [amount_add,List.length_append,hv1,hv2,hv3,hv4,ha1,ha2,ha3,ha4,hb1,hb2,hb3,hb4] <;> ring

end Net
end RenewableSelfRevision.TrialAudit
