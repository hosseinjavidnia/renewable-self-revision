import RenewableSelfRevision.ReturnTime.Observe
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open Filter Set
open scoped ENNReal Classical
variable {S : Type*} {P : Chain S} {h : Mass S}

def occupation (P : Chain S) (h : Mass S) (o i : S) := P.green o i * h i
def augmented (P : Chain S) (h : Mass S) (o i : S) := P.green o i * (1+h i)

theorem thin (D : Drift P h) (o : S) :
    send (augmented P h o) (go P h) = send (P.green o) P.K := by
  ext i
  refine tsum_congr fun j => ?_
  have hi := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,D.holding j⟩
  have hh : 1+h j ≠ 0 := by simp
  rw [augmented,go,mul_assoc, ENNReal.mul_div_cancel hh hi.ne]

theorem unthin (D : Drift P h) (o i : S) :
    augmented P h o i * take h i = occupation P h o i := by
  have hi := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,D.holding i⟩
  have hh : 1+h i ≠ 0 := by simp
  rw [augmented,take,mul_assoc, ENNReal.mul_div_cancel hh hi.ne,occupation]

theorem excessive [Countable S] (D : Drift P h) (o : S) :
    send (occupation P h o) (sample P h) ≤ occupation P h o := by
  have hh (n : ℕ) :
      send (occupation P h o) (fun i => arrivals P h i n) ≤ augmented P h o := by
    induction n with
    | zero => intro j; simp [send,arrivals]
    | succ n ih =>
      intro j
      rw [enter]
      apply (add_le_add_left (send_mono (go P h) ih j) _).trans
      rw [thin D]
      exact (add_le_add_left (P.excess o j) _).trans_eq (by
        rw [augmented,mul_add,mul_one,add_comm,occupation])
  intro j
  rw [observe]
  exact (mul_le_mul' (iSup_le (fun n => hh n j)) le_rfl).trans_eq (unthin D o j)

variable {v p : Mass S} {K : Rows S}

theorem mass (hv : ∀ i, ∑' j, K i j = 1) (p : Mass S) :
    ∑' i, send p K i = ∑' i, p i := by
  unfold send
  rw [ENNReal.tsum_comm]
  simp [ENNReal.tsum_mul_left,hv]

theorem exact_mass (ht : ∑' i, p i ≠ ⊤) (he : v ≤ p) (h : ∑' i, v i = ∑' i, p i) :
    v = p := by
  ext i
  apply le_antisymm (he i)
  by_contra! hi
  exact (ENNReal.tsum_lt_tsum (ne_of_eq_of_ne h ht) he hi).ne h

theorem fixed [Countable S] (D : Drift P h) (o : S)
    (ht : ∀ i, ∑' j, sample P h i j = 1) :
    send (occupation P h o) (sample P h) = occupation P h o :=
  exact_mass (finite_cycle D o).2.ne (excessive D o) (mass ht _)

end RenewableSelfRevision.ReturnTime
