import RenewableSelfRevision.Supply.Optimal

noncomputable section
namespace RenewableSelfRevision.Supply.Menu.UnitLaw
open Finset Real Entry Entry.Graph Filter Topology Euler Sparse
open scoped Classical
variable {S E A J X Y : Type} [Fintype X]

/-- At one paid word, assigning all its mass to a single permitted
successor, or killing it, suffices to dominate a split. -/
theorem discard {u : X → ℝ} {a : ℝ} {D : Set X}
    (hu : 0 ≤ u) (hs : ∑ j, u j ≤ a) (hd : ∀ j, 0 < u j → j ∈ D)
    {v : X → ℝ} (hv : 0 ≤ v) :
    (∑ j, u j * v j) = 0 ∨ ∃ i ∈ D, ∑ j, u j * v j ≤ a * v i := by
  let s := univ.filter (fun j => 0 < u j)
  by_cases h : s.Nonempty
  · obtain ⟨i,hi,he⟩ := exists_max_image s v h
    refine Or.inr ⟨i,hd i (mem_filter.mp hi).2,?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (hv i))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rcases (show 0 ≤ u j from hu j).eq_or_lt with hz|hh
    · simp [←hz]
    exact mul_le_mul_of_nonneg_left (he j (mem_filter.mpr ⟨hj,hh⟩)) hh.le
  left
  exact sum_eq_zero fun j hj => by
    have hz : u j ≤ 0 := not_lt.mp fun ha => h ⟨j,mem_filter.mpr ⟨hj,ha⟩⟩
    rw [le_antisymm hz (hu j),zero_mul]

variable [Fintype E] [Fintype A] {M : Menu S E A J}
  {L : M.UnitLaw X} {q : E → ℕ} {t d : ℝ} {v : X → ℝ}

structure Policy (A X E Y : Type) [Fintype A] where
  lottery : ℕ → Y → X → A → ℝ
  nn : ∀ n y i a, 0 ≤ lottery n y i a
  total : ∀ n y i, ∑ a, lottery n y i a ≤ 1
  update : ℕ → Y → X → E → X → Y

def paths (L : M.UnitLaw X) (q : E → ℕ) (u : Policy A X E Y) :
    ℕ → X → Y → (ℕ → ℝ) → ℝ
  | 0,_,_,f => f 0
  | n+1,i,y,f => ∑ a, u.lottery n y i a * ∑ e, if a=M.plan e then
      ∑ j, L.weight i e j * paths L q u n j (u.update n y i e j)
        (fun k => f (q e + k)) else 0

theorem path_bound {i j : X} {C : ℝ} {f : ℕ → ℝ}
    (hd : 0 ≤ d) (hv : ∀ k, 1 ≤ v k)
    (hu : ∀ k, reach L.graph i k → ∀ a, L.row q t k a v ≤ d * v k)
    (hC : 0 ≤ C) (hf : ∀ m : ℕ, f m ≤ C * exp (t*m)) (hj : reach L.graph i j)
    (u : Policy A X E Y) (y : Y) (n : ℕ) :
    L.paths q u n j y f ≤ C * d^n * v j := by
  induction n generalizing f C j y with
  | zero =>
    rw [paths,pow_zero,mul_one]
    exact (by simpa using hf 0 : f 0 ≤ C).trans (le_mul_of_one_le_right hC (hv j))
  | succ n ih =>
    rw [paths,pow_succ,←mul_assoc C, mul_assoc (C*d^n)]
    refine le_trans ?_ (mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg hC (pow_nonneg hd n))
        (mul_nonneg hd (zero_le_one.trans (hv j)))) (u.total n y j))
    rw [sum_mul]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (u.nn n y j a)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu j hj a)
      (mul_nonneg hC (pow_nonneg hd _)))
    rw [row,mul_sum]
    refine sum_le_sum fun e _ => ?_
    split
    · rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rcases (show 0 ≤ L.weight j e k from L.nn j e k).eq_or_lt with hz|hh
      · simp [←hz]
      have ht (m : ℕ) : f (q e+m) ≤ C*exp (t*q e)*exp (t*m) := by
        simpa [Nat.cast_add,mul_add,exp_add,mul_assoc] using hf (q e+m)
      exact (mul_le_mul_of_nonneg_left (ih (mul_nonneg hC (exp_pos _).le) ht
        (hj.tail (graph_iff.mpr ⟨_,hh⟩)) _) hh.le).trans_eq (by ring)
    rw [mul_zero]

end RenewableSelfRevision.Supply.Menu.UnitLaw
