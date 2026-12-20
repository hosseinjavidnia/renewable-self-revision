import RenewableSelfRevision.TrialAudit.Repeat
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical
open Finset
namespace Net
variable {S : Type} {g : Net S} {x y z : State S} {u v : List (Op S)}

variable [Fintype S]
theorem path_start (h : Capable g) (z : Bool) (n : ℕ) :
    ∃ u v, Path g (startAt S z) u (g.armed z) ∧ Path g (g.armed z) v (g.armed z) ∧
      (u++v).length = Fintype.card S + g.capacity + 4 + 2*n*(g.cost+3) ∧
      amount switched (u++v) = 2*n ∧ amount input (u++v) =
        Fintype.card S + g.capacity + 3 + 2*n*(g.cost+1) := by
  obtain ⟨u,hu,hl,hm⟩ := assemble h z
  obtain ⟨v,hv,hv1,hv2,hv3,hv4⟩ := turns h z n
  let w : List (Op S) := [.damage,.close g.start]
  have hw : Path g (g.armed z) w (g.armed z) := patch h z
  have ha : amount input u = Fintype.card S + g.capacity + 2 := by
    have hc (j : Op S) : input j ≤ 1 := by cases j <;> simp [input]
    have hu' (l : List (Op S)) : amount input l ≤ l.length := by
      induction l with
      | nil => exact le_rfl
      | cons i l ih => rw [switch_count,List.length_cons]; exact by have := hc i;omega
    have he := hu.ledger (fun _ => 1) (fun _ => le_rfl)
    have hq : accept (S:=S) (fun _ => 1) = input := by ext i; simp [accept]
    rw [hq] at he
    have h0 : stock (startAt S z) = 0 := rfl
    have h1 : stock (g.armed z) = Fintype.card S + g.capacity + 2 := by
      simp [armed,steady,stock];omega
    have := hu' u
    omega
  have hh : amount input w = 1 ∧ amount switched w = 0 ∧ w.length = 2 := ⟨rfl,rfl,rfl⟩
  refine ⟨u,w++v,hu,hw.append hv,?_,?_,?_⟩ <;>
    simp only [amount_add,List.length_append,ha,hm,hl,hh.1,hh.2.1,hh.2.2,hv1,hv2,hv3] <;> omega

theorem fallback (h : Capable g) (hr : g.raw) (z : Bool) :
    ∃ j, Path g (g.armed z) [.flip,.unseat,.add j (!z)] (g.armed (!z)) ∧
      amount switched [.flip,.unseat,.add j (!z)] = 0 := by
  obtain ⟨j,hj⟩ := h.mount (!z)
  exact ⟨j,.next trivial (.next ⟨by simp [move,armed,steady],hr⟩
    (.next ⟨rfl,mem_univ _,hj⟩ .endAt)),rfl⟩

theorem refillRaw (h : Capable g) (z : Bool) :
    ∃ u, Path g (steady z 0) u (g.armed z) ∧ amount switched u = 0 := by
  obtain ⟨i,hi⟩ := h.intake
  exact ⟨_,replenish h z hi (Nat.zero_add _),same _ _ rfl⟩

omit [Fintype S] in
theorem noStart (h : ¬g.enabled) (he : x.live = ∅) (hp : Path g x u y) :
    y.live = ∅ := by
  induction hp with
  | endAt => exact he
  | @next x y i u hi _ ih =>
    apply ih
    cases i <;> simp_all [fires,move]

omit [Fintype S] in
theorem noSwitch {z : Bool} (h : ∀ i, ¬g.switch i z)
    (hx : x.route = some z) (i : S) : ¬g.fires x (.invert i) := by
  simp [fires,hx,h]

def renewable (g : Net S) : Prop :=
  (∀ i z, ∃ j, Path g (g.armed z) [.remove i,.grow j i] (g.armed z)) ∧
  (∀ z, Path g (g.armed z) [.damage,.close g.start] (g.armed z)) ∧
  (∀ z n, ∃ u, Path g (startAt S z) u (g.armed z) ∧ amount switched u = 2*n ∧
    u.length = Fintype.card S + g.capacity + 4 + 2*n*(g.cost+3) ∧
    ∀ (r : State S → Op S → ℝ) (b : State S → ℝ),
      (∀ a i, g.fires a i → 0 < r a i ∧ r a i ≤ b a) → 0 < toll r b g (startAt S z) u)

theorem renewable_of (h : Capable g) : g.renewable := by
  refine ⟨fun i z => service h z i,patch h,fun z n => ?_⟩
  obtain ⟨u,v,hu,hv,hl,hm,_⟩ := path_start h z n
  exact ⟨_,hu.append hv,hm,hl,fun _ _ hi => (hu.append hv).probability hi⟩

end Net
end RenewableSelfRevision.TrialAudit
