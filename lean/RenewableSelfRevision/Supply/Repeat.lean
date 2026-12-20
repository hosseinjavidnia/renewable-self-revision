import RenewableSelfRevision.Supply.Pay

noncomputable section
namespace RenewableSelfRevision.Supply.Menu.UnitLaw
open Finset Real Entry Entry.Graph Filter Topology Euler
open scoped Classical
variable {S E A J X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {r : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {σ : ℕ → X → A} {τ : ℕ → S → A} {f : ℕ → ℝ} {K B : ℝ} {n : ℕ}

def quota (q : E → ℕ) (x : E → ℝ) := ∑ e, x e * q e

theorem quota_counts (hc : integralCounts x N c) : (total q c:ℝ) = N*quota q x := by
  simp [quota,total,hc.2,mul_sum,mul_assoc]

theorem fresh (hx : x ∈ M.flows D) (hc : integralCounts x N c)
    (hi : L.enough i (K*N)) : L.reserve K N i c := by
  refine ⟨by rwa [counts_total hx.1.1 hc],fun t => (hi t).trans (le_add_of_nonneg_right ?_)⟩
  have hh : left M c t = N * mean M.material x t := by simp [left,hc.2,mean,mul_sum,mul_assoc]
  rw [hh]
  exact mul_nonneg (Nat.cast_nonneg _) ((M.flows_iff.mp hx).2.1 t)

def cyclic (L : M.UnitLaw X) (N : ℕ) (τ : ℕ → S → A) (n : ℕ) (i : X) :=
  τ (n%N) (L.mode i)

theorem repeat_mass (h : L.Replay K B) (hB : 2*K*N ≤ B) (hf : 0 ≤ f)
    (hx : x ∈ M.flows D) (hc : integralCounts x N c) (hi : L.enough i (K*N))
    (hr : L.mode i = r) (k : ℕ) :
    M.cycleMass r τ N c ^ k * f (k * total q c) ≤ L.run q (L.cyclic N τ) (k*N) i f := by
  induction k generalizing i f with
  | zero => simp [run]
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.succ_mul,Nat.succ_mul]
    change mass M.toGraph r (fun j => M.select (τ j)) N r c * _ ≤ _
    have ht (j) (hj : j < N) (i : X) : L.cyclic N τ (k*N+j) i = τ j (L.mode i) := by
      simp [cyclic,Nat.add_mod,Nat.mod_eq_of_lt hj]
    have hu := funded_mass (q:=q) (r:=r) (C:=M.cycleMass r τ N c ^ k * f (k * total q c + total q c)) h hB hf τ ht (counts_total hx.1.1 hc) le_rfl (fresh hx hc hi)
    rw [hr] at hu
    apply hu
    intro j hj hh
    simpa [add_comm] using ih (f:=fun m => f (total q c + m)) (fun m => hf (total q c + m)) hh hj

def uses (q : E → ℕ) (w : List E) := (w.map q).sum

theorem fund_prefix (h : L.Replay K B) (hf : 0 ≤ f)
    {w : List E} (hw : M.toGraph.walk (L.mode i) r w)
    (ht : ∀ u : List E, ∀ e v, w=u++e::v → τ (v.length%N) (M.src e) = M.plan e)
    (hi : L.enough i (K*N + K*w.length)) (hB : K*N + K*w.length ≤ B)
    (k : ℕ) {C : ℝ} (hh : ∀ j, L.mode j = r → L.enough j (K*N) →
      C ≤ L.run q (L.cyclic N τ) (k*N) j (fun n => f (uses q w+n))) :
    product M.p w * C ≤ L.run q (L.cyclic N τ) (k*N + w.length) i f := by
  induction w generalizing i f with
  | nil =>
    simp [product]
    simpa [uses] using hh i hw.2 (by simpa using hi)
  | cons e w ih =>
    have he := hw.1.1
    have hu : K*N + K*(e::w).length = K*N + K*w.length+K := by simp; ring
    rw [hu] at hB
    have hi' : L.enough i K := fun t => le_trans
      (by rw [hu]; exact le_add_of_nonneg_left (add_nonneg
        (mul_nonneg h.nn (Nat.cast_nonneg _)) (mul_nonneg h.nn (Nat.cast_nonneg _)))) (hi t)
    rw [List.length_cons,Nat.add_succ,run]
    have ht' : L.cyclic N τ (k*N+w.length) i = M.plan e := by
      simpa [cyclic,Nat.add_mod,he] using ht [] e w rfl
    change M.p e * product M.p w * C ≤ _
    rw [mul_assoc]
    refine le_trans ?_ (single_le_sum (f:=fun e => if L.cyclic N τ (k*N+w.length) i = M.plan e
      then ∑ j, L.weight i e j * L.run q (L.cyclic N τ) (k*N+w.length) j
        (fun m => f (q e + m)) else 0) ?_ (mem_univ e))
    · dsimp only
      rw [if_pos ht']
      apply L.single_word h hi' he
      intro j hj
      have hw' : M.toGraph.walk (L.mode j) r w := by
        rw [←(L.faithful i e j hj).2]
        exact ⟨hw.1.2,hw.2⟩
      apply ih (fun m => hf (q e + m)) hw' (fun u d v hv => ht (e::u) d v (by simp [hv]))
        (fun t => L.covered h hi' hj hB (hu.ge.trans (hi t)))
        ((le_add_of_nonneg_right h.nn).trans hB)
      intro l hl hh'
      simpa [uses,add_assoc] using hh l hl hh'
    · intro a _
      dsimp only
      split
      · exact sum_nonneg fun j _ => mul_nonneg (L.nn i a j) (L.run_nn (fun m => hf (q a + m)))
      exact le_rfl

end RenewableSelfRevision.Supply.Menu.UnitLaw
