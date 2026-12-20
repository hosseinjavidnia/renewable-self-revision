import RenewableSelfRevision.Recovery.Stage
import RenewableSelfRevision.Exchange.Ledger
import RenewableSelfRevision.Response.Ledger
import RenewableSelfRevision.Chamber.Fill
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Account

/-- Aggregate work balance measured in packets. 'program' includes pads and
meter receipts, 'physical' excludes transfer and maintenance packets. -/
def closed (start stop fuel waste physical program r transfers : ℤ) :=
  stop + waste + physical + program + r*transfers = start + fuel

theorem metering {x y i e p d r u : ℤ} (h : closed x y i e p d r u)
    {active pad : ℤ} (hd : d = active+pad) (pairs : ℕ) :
    y+e = x+(i+pairs)-(active+pairs)-p-pad-r*u := by
  unfold closed at h;omega

theorem join {x y z i j e f p q d c r u v : ℤ}
    (h : closed x y i e p d r u) (k : closed y z j f q c r v) :
    closed x z (i+j) (e+f) (p+q) (d+c) r (u+v) := by
  unfold closed at *
  rw [mul_add];omega

section C
open RenewableSelfRevision.Response.Ledger

variable {W : ℤ} {M : Bool → ℤ} {x y : State} {l : List RenewableSelfRevision.Response.Ledger.Frame}

theorem first (h : Run W M x l y) (hx : ∀ i, cap W (M i) (x i)) (n : ℕ) : ∃ t, Run W M x (l.take n) t := by
  induction h generalizing n with
  | start h => exact ⟨_,by simp;exact Run.start h⟩
  | @more x y e l h _ ih =>
    cases n with
    | zero =>
      simp only [List.take_zero]
      exact ⟨x,Run.start hx⟩
    | succ n =>
      obtain ⟨t,ht⟩ := ih h.capacity n
      exact ⟨t,.more h ht⟩

theorem chamber (h : Run W M x l y) (r : ℤ) :
    closed (∑ i, (x i).work) (∑ i, (y i).work)
      (∑ i, sum l (fun _ e => (e i).fuel))
      (∑ i, sum l (fun u e => drop (e i).a (u i).work))
      (∑ i, sum l (fun _ e => (e i).physical))
      (∑ i, (sum l (fun _ e => (e i).learn)+sum l (fun _ e => (e i).control))) r 0 := by
  simp only [closed,h.work,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_zero]
  ring

end C

section X
open RenewableSelfRevision.Exchange RenewableSelfRevision.Exchange.Ledger

theorem pair {r W L : ℕ} {x : State} {as : List Input}
    (h : feasible r W L x as) (n : ℕ) :
    let l := as.take n
    closed (held x) (held (endState r x l)) (l.map fresh).sum (total r x l waste)
      (l.map build).sum (l.map ctrl).sum r
      (∑ i, ((l.map (fun a => transfer (a i))).sum +
        (l.map (fun a => maintenance true (a i))).sum +
        (l.map (fun a => maintenance false (a i))).sum) : ℕ) := by
  unfold closed
  exact_mod_cast work_account (prefix_run h n)

end X
end Account
end RenewableSelfRevision.Recovery
