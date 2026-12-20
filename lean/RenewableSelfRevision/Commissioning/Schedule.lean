import RenewableSelfRevision.Commissioning.Support
import RenewableSelfRevision.Recovery.Bill

noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset RenewableSelfRevision.Formation RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape
open RenewableSelfRevision.Recovery.Tape.Design RenewableSelfRevision.Recovery.Sizing
open scoped Classical

variable {α r : ℝ} (c : Cost α r)

/-- A unit of work here is an elementary control or storage packet.
The two free-running guards are elapsed hazards. Their setup and
teardown are booked at monitor and disposal. Each bank frame has the
same allowance as a full applicant frame. The first 1 reserves the
unprotected initialization write and the last 1 the full powered use. -/
def frames (l k : ℕ) := 1 + 74*c.n + 5*k + l + 1
def block (P d K : ℕ) := (P+1)*(1+bits ((tank K).W+1))^d
def units (n : ℕ) : Guard → ℕ
  | .live | .quiet => 0
  | .monitor => 2*n+2
  | .stage => 2*n+2
  | .paperwork => 2*n+2
  | .proof => 2*n+2
  | _ => 1

def program (n : ℕ) := (∑ g, units n g) + n
def padding (n P d K : ℕ) := program n * block P d K
def mark (l n P k : ℕ) := (frames c l k * program n * (P+1))^2

theorem sufficient (l n P d k K : ℕ) :
    frames c l k * padding n P d K ≤ cost (mark c l n P k) 1 (2*d) K := by
  let A := frames c l k * program n * (P+1)
  let B := (1+bits ((tank K).W+1))^d
  have hh : A*B ≤ A^2+B^2 := by nlinarith
  rw [cost,Nat.mul_comm 2 d,pow_mul,one_mul,mark,padding,block]
  simpa only [A,B,mul_assoc] using hh

variable {l n P d k K : ℕ}
theorem payment (h : cost (mark c l n P k) 1 (2*d) K < K.sqrt) :
    let D := padding n P d K
    0 < D ∧ (1+74*c.n+5*k+l)*D + D < K.sqrt ∧ D ≤ K ∧
    (∀ i ≤ 1+74*c.n+5*k+l, i*D+D ≤ K) ∧
    (∀ pref rest work, pref+rest ≤ D → work+pref = (tank K).W → ∀ u,
      let B := tank K
      let read := min B.W (work+u)
      rest+B.a+B.b ≤ read ∧ (read=B.W ↔ pref ≤ u) ∧
      0.85 ≤ (((read-rest-B.a-B.b:ℕ):ℝ)+1)/(B.W+2) ∧
      ∀ j ≤ rest+B.a+B.b, j ≤ read) ∧
    ∀ e a : Bool, (Exchange.atGuard (Exchange.due K) (Exchange.reserve K) D e a ↔ a = e) ∧
      Renewal.bothPaid (3*Exchange.due K+Exchange.reserve K) (Exchange.due K) D
        (Exchange.due K) a := by
  intro D
  have hp : 0 < D := by
    have hu : 0 < ∑ g, units n g :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨.supply,mem_univ _,by simp [units]⟩
    unfold D padding program block
    positivity
  have hh := lt_of_le_of_lt (sufficient c l n P d k K) h
  rw [frames,add_mul,one_mul] at hh
  change _ * D + D < _ at hh
  have hs : K.sqrt ≤ K := Nat.sqrt_le_self K
  have hd : D ≤ K := by omega
  refine ⟨hp,hh,hd,fun i hi => ?_,fun _ _ _ h₁ h₂ u =>
    Account.through_timeout (h₁.trans hd) u h₂,fun e a => ?_⟩
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _).trans (hh.le.trans hs)
  exact ⟨(Exchange.all_guards hd e a).1,(Exchange.all_guards hd e a).2.1⟩

theorem fit {H M : ℕ} {η ε τ v : ℝ} (t : Calendar H M η ε τ v) (P d K : ℕ) :
    let g := fun j => units t.tests j * block P d K
    let j := fun _ : Fin t.tests => block P d K
    let S := t.reserve g j
    t.jobs g j = padding t.tests P d K ∧
    padding t.tests P d K * S.width < t.study.T/2 ∧
    ∀ b ≤ padding t.tests P d K, b * S.width < t.study.T/2 := by
  intro g j S
  have he : t.jobs g j = padding t.tests P d K := by
    simp [Calendar.jobs,g,j,padding,program,add_mul,sum_mul]
  have ht := t.fits g j
  change t.jobs g j * S.width < _ at ht
  rw [he] at ht
  exact ⟨he,ht,fun b hb => (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hb) S.hw.le).trans_lt ht⟩

end RenewableSelfRevision.Commissioning
