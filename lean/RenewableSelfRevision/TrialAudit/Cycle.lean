import RenewableSelfRevision.TrialAudit.Remount
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

namespace Net
variable {S : Type} {g : Net S} {x : State S} {u : List (Op S)}
def Limits (g : Net S) (r : State S → Op S → ℝ) (b : State S → ℝ) (l L : ℝ) :
    State S → List (Op S) → Prop
  | _,[] => True
  | x,i::u => l ≤ r x i ∧ r x i ≤ b x ∧ b x ≤ L ∧ Limits g r b l L (g.move x i) u

theorem toll_lower {r : State S → Op S → ℝ} {b : State S → ℝ} {l L : ℝ}
    (hl : 0 < l) (hL : 0 < L) (hi : Limits g r b l L x u) :
    (l/L)^u.length ≤ toll r b g x u := by
  induction u generalizing x with
  | nil => simp [toll]
  | cons i u ih =>
    rw [Limits] at hi
    rw [toll,List.length_cons,pow_succ']
    have hv := (hl.trans_le hi.1).trans_le hi.2.1
    exact mul_le_mul ((div_le_div_of_nonneg_right hi.1 hL.le).trans
      (div_le_div_of_nonneg_left (hl.trans_le hi.1).le hv hi.2.2.1))
      (ih hi.2.2.2) (by positivity) (div_nonneg (hl.trans_le hi.1).le hv.le)

variable [Fintype S]
def leg (g : Net S) (i j k : S) : List (Op S) :=
  .flip :: .invert i :: .grow j i :: List.replicate g.cost (.charge k)
theorem cyclic (h : Capable g) (z : Bool) (n : ℕ) :
    ∃ i j k l m p, ∃ v : List (Op S), Path g (startAt S z) v (g.armed z) ∧
      ∃ w, w = v ++ [.damage,.close g.start] ++
          (List.replicate n (leg g i j k ++ leg g l m p)).flatten ∧
        Path g (startAt S z) w (g.armed z) ∧
        w.length = Fintype.card S + g.capacity + 4 + 2*n*(g.cost+3) ∧
        amount switched w = 2*n ∧
        ∀ r b a B, 0 < a → 0 < B → Limits g r b a B (startAt S z) w →
          (a/B)^(Fintype.card S + g.capacity + 4 + 2*n*(g.cost+3)) ≤ toll r b g (startAt S z) w := by
  obtain ⟨v,hv,hl,hm⟩ := assemble h z
  obtain ⟨i,j,k,_,_,_,ha,_⟩ := shift h z
  obtain ⟨l,m,p,_,_,_,hb,_⟩ := shift h (!z)
  rw [Bool.not_not] at hb
  let pair := leg g i j k ++ leg g l m p
  have hh : Path g (g.armed z) pair (g.armed z) := ha.append hb
  let u := v ++ [.damage,.close g.start]
  have hw : Path g (startAt S z) u (g.armed z) := hv.append (patch h z)
  have hc : Path g (g.armed z) (List.replicate n pair).flatten (g.armed z) ∧
      (List.replicate n pair).flatten.length = 2*n*(g.cost+3) ∧
      amount switched (List.replicate n pair).flatten = 2*n := by
    induction n with
    | zero => exact ⟨.endAt,by simp,by simp [amount]⟩
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons]
      have hp : amount switched pair = 2 := by
        simp [amount,pair,leg,switched,List.map_replicate,List.sum_replicate]
      have hlen : pair.length = 2*(g.cost+3) := by simp [pair,leg]; omega
      refine ⟨hh.append ih.1,?_,?_⟩
      · rw [List.length_append,hlen,ih.2.1]; ring
      rw [amount_add,hp,ih.2.2]; ring
  have he : (u ++ (List.replicate n pair).flatten).length =
      Fintype.card S + g.capacity + 4 + 2*n*(g.cost+3) := by
    simp [u,hl,hc.2.1]; omega
  refine ⟨i,j,k,l,m,p,v,hv,_,rfl,hw.append hc.1,he,?_,?_⟩
  · rw [amount_add,amount_add,hm,hc.2.2]
    change 0+0+2*n = _
    omega
  intro r b a B ha' hb' hi
  rw [← he]
  exact toll_lower ha' hb' hi
end Net
end RenewableSelfRevision.TrialAudit
