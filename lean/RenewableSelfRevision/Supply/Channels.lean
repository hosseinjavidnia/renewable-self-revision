import RenewableSelfRevision.Supply.Forcing

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Matrix Sparse
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {R : ℝ}
  {d : ℕ} {o : S}

omit [Fintype S] [DecidableEq S] in
theorem unit_nn (nn : NN K) (hr : 0 < R) : NN (unit K R) :=
  fun i j => mul_nonneg (inv_pos.mpr hr).le (nn i j)

theorem row_nn (nn : NN K) (hr : 0 < R) (n : ℕ) (i : S) :
    0 ≤ row K R n i :=
  vec_nn (pow_nn (unit_nn nn hr) n) (u:=1) (fun _ => one_pos.le) i

theorem row_pos (nn : NN K) (hr : 0 < R) (n : ℕ) {i : S} (hi : 0 < root K i) :
    0 < row K R n i := by
  induction n generalizing i with
  | zero => simp [row]
  | succ n ih =>
    obtain ⟨v,_,hp,_,he,_⟩ := vectors nn
    have hh : 0 < rowSum K (component K i) v i := (he i).symm ▸ mul_pos hi (hp i)
    unfold rowSum at hh
    obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (by
      intro j _; split; exact mul_nonneg (nn _ _) (hp _).le; exact le_rfl)).mp hh
    rw [row_succ]
    apply sum_pos' fun k _ => mul_nonneg (unit_nn nn hr _ _) (row_nn nn hr n k)
    split at hj
    next h =>
      exact ⟨j,mem_univ _,mul_pos (mul_pos (inv_pos.mpr hr) (pos_of_mul_pos_left hj (hp j).le))
        (ih ((root_eq h).symm ▸ hi))⟩
    exact False.elim ((lt_irrefl _) hj)

def resolved (K : Matrix S S ℝ) (R : ℝ) (d : ℕ) (o : S) :=
  ∀ t, degree (depth K R o) (sample K R d t o) ∧
    (0 < depth K R o → lead (depth K R o) (sample K R d t o))

variable (nn : NN K) (hr : 0 < R) (hs : ∀ j, cross K o j → resolved K R d j)
include nn hr hs

theorem hop_bound (t : ℕ) (i : component K o) (j : S) :
    degree (tailDepth K R o) (hop K R d t o i.val j) := by
  unfold hop
  split
  · exact degree.zero _
  next hj =>
    rcases (nn i.val j).eq_or_lt with hz|hh
    · simp [unit,←hz,degree.zero]
    have hc : cross K o j := ⟨hj,i.val,i.property,hh⟩
    exact (((hs j hc t).1).inc hc.le).scale (unit_nn nn hr _ _)

theorem force_bound (t k : ℕ) (i : component K o) :
    degree (tailDepth K R o) (force K R d t o k i) := by
  induction k generalizing i with
  | zero => exact degree.zero _
  | succ k ih =>
    rw [force]
    exact (degree.sum (hop_bound nn hr hs _ i)).add (.sum (fun j =>
      (ih j).scale (unit_nn nn hr i.val j.val)))

theorem channel_bound (t : ℕ) (i : component K o) :
    degree (tailDepth K R o) (channel K R d t o i) :=
  (degree.constant (row_nn nn hr t i.val) _).add (force_bound nn hr hs _ _ i).delay

theorem channel_pos (hd : 0 < d) (hk : 0 < depth K R o) :
    ∃ i : component K o, ∀ t, lead (tailDepth K R o) (channel K R d t o i) := by
  rcases (Nat.zero_le (tailDepth K R o)).eq_or_lt with he|hh
  · have ho : root K o = R := by
      have ht := depth_split K R o
      rw [←he,add_zero,top] at ht
      split at ht
      · assumption
      · omega
    refine ⟨⟨o,self_mem _ _⟩,fun t => ?_⟩
    have hp := lead.constant (row_pos nn hr t (i:=o) (by rwa [ho]))
    rw [he] at hp
    exact hp.add (force_bound nn hr hs _ _ _).delay
  obtain ⟨j,hj,hk'⟩ := exit_depth hh
  obtain ⟨i,hi,hij⟩ := hj.2
  let I : component K o := ⟨i,hi⟩
  refine ⟨I,fun t => ?_⟩
  have hp : lead (tailDepth K R o) (force K R d t o d I) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [force]
    refine (lead.sum (hop_bound nn hr hs _ I) (i:=j) ?_).add (.sum (fun a =>
      (force_bound nn hr hs _ _ a).scale (unit_nn nn hr i a.val)))
    rw [hop,if_neg hj.1,←hk']
    exact ((hs _ hj _).2 (by omega)).scale (mul_pos (inv_pos.mpr hr) hij)
  rw [channel,add_comm]
  exact hp.delay.add (.constant (row_nn nn hr _ _) _)

end RenewableSelfRevision.Supply
