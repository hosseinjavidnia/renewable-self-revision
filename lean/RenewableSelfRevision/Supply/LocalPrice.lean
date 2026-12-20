import RenewableSelfRevision.Supply.LiftSupport

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler Sparse
open scoped Classical
variable {S E A J X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {r : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {t : ℝ} {w : J ⊕ S ⊕ S → ℝ}

def load (M : Menu S E A J) (q : E → ℕ) (t : ℝ) : Graph (S × A) E where
  src := M.rows.src
  dst := M.rows.dst
  p e := M.p e * exp (t*q e)
  pos e := mul_pos (M.pos e) (exp_pos _)

theorem load_entropy [Fintype S] [Fintype A] :
    (M.load q t).entropy x = M.value x + t * UnitLaw.quota q x := by
  have he : (M.load q t).out x = M.rows.out x := rfl
  rw [value,entropy,entropy,he]
  have hh : (∑ e, x e * log ((M.load q t).p e)) =
      (∑ e, x e * log (M.rows.p e)) + t * UnitLaw.quota q x := by
    rw [UnitLaw.quota,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    change x e * log (M.p e * exp (t*q e)) = x e * log (M.p e) + _
    rw [log_mul (M.pos _).ne' (exp_pos _).ne',log_exp]
    ring
  rw [hh]
  ring

namespace UnitLaw

def row (L : M.UnitLaw X) (q : E → ℕ) (t : ℝ) (i : X) (u : A) (v : X → ℝ) :=
  ∑ e, if u=M.plan e then ∑ j, L.weight i e j * exp (t*q e) * v j else 0

def part (C : Set X) (v : X → ℝ) (j : X) := if j ∈ C then v j else 0

variable [Fintype S] [Fintype J]

def potential (L : M.UnitLaw X) (w : J ⊕ S ⊕ S → ℝ) (i : X) :=
  exp (charge L.budget w i)

omit [Fintype E] in
theorem tilted {e : E} (hw : 0 ≤ w) (he : 0 < L.weight i e j) :
    L.potential w j ≤ exp (charge M.data w e) * L.potential w i := by
  rw [potential,potential,←exp_add,exp_le_exp,charge,charge,charge,←sum_add_distrib]
  exact sum_le_sum fun u _ =>
    (mul_le_mul_of_nonneg_left ((book_all he u).trans_eq (add_comm ..)) (hw u)).trans_eq (mul_add ..)

theorem local_price {C : Set X} {v : X → ℝ} (hw : 0 ≤ w)
    (hd : ∀ e j, 0 < L.weight i e j → j ∈ C → e ∈ D)
    (hv : ∀ j ∈ C, v j = L.potential w j) (u : A) (q : E → ℕ) (t : ℝ) :
    L.row q t i u (part C v) ≤
      (M.load q t).out (priced (M.load q t) D (charge M.data w)) (L.mode i,u) *
        L.potential w i := by
  rw [row,out,sum_mul]
  refine sum_le_sum fun e _ => ?_
  have h0 : 0 ≤ (@ite ℝ ((M.load q t).src e = (L.mode i,u)) (Classical.propDecidable _)
      (priced (M.load q t) D (charge M.data w) e) 0) * L.potential w i :=
    mul_nonneg (by split; exact priced_nn ..; exact le_rfl) (exp_pos _).le
  by_cases hu : u=M.plan e
  · rw [if_pos hu]
    by_cases ha : ∃ j ∈ C, 0 < L.weight i e j
    · obtain ⟨j,hj,he⟩ := ha
      have hh : (M.load q t).src e = (L.mode i,u) :=
        Prod.ext (L.faithful i e j he).1 hu.symm
      rw [if_pos hh,priced,if_pos (hd e j he hj)]
      change _ ≤ M.p e * exp _ * exp _ * _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (L.bound i e)
        (exp_pos _).le) (exp_pos _).le) (exp_pos _).le)
      rw [sum_mul,sum_mul,sum_mul]
      refine sum_le_sum fun k _ => ?_
      rw [mul_assoc (L.weight i e k * exp _)]
      rcases (show 0 ≤ L.weight i e k from L.nn i e k).eq_or_lt with hz|hh
      · simp [←hz]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (L.nn i e k) (exp_pos _).le)
      unfold part
      split
      next hk => rw [hv k hk]; exact tilted hw hh
      exact (mul_pos (exp_pos _) (exp_pos _)).le
    apply le_trans _ h0
    exact sum_nonpos fun j _ => by
      by_cases hj : j ∈ C
      · have hz := le_antisymm (le_of_not_gt (fun h => ha ⟨j,hj,h⟩))
          (show 0 ≤ L.weight i e j from L.nn i e j)
        simp [hz]
      simp [part,hj]
  rw [if_neg hu]
  exact h0

end UnitLaw
end RenewableSelfRevision.Supply.Menu
