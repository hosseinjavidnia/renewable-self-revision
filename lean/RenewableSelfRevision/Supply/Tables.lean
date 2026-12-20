import RenewableSelfRevision.Supply.Mixture

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler
open scoped Classical Nat
variable {S E A J : Type} [Fintype E] {D : Set E} {x : E → ℝ} {M : Menu S E A J}
  {a : S → A}

def menuProb (M : Menu S E A J) (x : E → ℝ) (a : S → A) (i : S) (u : A) :=
  if 0 < M.toGraph.out x i then M.rows.out x (i,u) / M.toGraph.out x i
  else if a i = u then (1:ℝ) else 0

def select (M : Menu S E A J) (b : S → A) (e : E) :=
  if b (M.src e) = M.plan e then M.p e else 0

def mixture (M : Menu S E A J) (x : E → ℝ) (a : S → A) (e : E) :=
  M.menuProb x a (M.src e) (M.plan e) * M.p e

theorem mix_nn (hx : Simplex x) : 0 ≤ M.menuProb x a := by
  intro i u
  change 0 ≤ M.menuProb x a i u
  unfold menuProb
  split
  next h => exact div_nonneg (M.rows.out_nn x hx.1 _) h.le
  split <;> simp

theorem mix_pos (hx : Simplex x) (e : E) (he : 0 < x e) : 0 < M.mixture x a e := by
  have hh := he.trans_le (M.toGraph.le_out _ hx.1 e)
  rw [mixture,menuProb,if_pos hh]
  exact mul_pos (div_pos (he.trans_le (M.rows.le_out _ hx.1 e)) hh) (M.pos e)

variable [Fintype A]
theorem mix_total (M : Menu S E A J) (x : E → ℝ) (a : S → A) (i : S) :
    ∑ u, M.menuProb x a i u = 1 := by
  by_cases hi : 0 < M.toGraph.out x i
  · have hh : ∑ u, M.rows.out x (i,u) = M.toGraph.out x i := by
      unfold out
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : M.src e = i <;> simp [rows,he]
    simp only [menuProb,if_pos hi,←sum_div,hh,div_self hi.ne']
  simp [menuProb,hi]

variable [Fintype S]
def tableProb (M : Menu S E A J) (x : E → ℝ) (a b : S → A) := ∏ i, M.menuProb x a i (b i)

omit [Fintype A] in
theorem table_nn (hx : Simplex x) : 0 ≤ M.tableProb x a := fun b =>
  prod_nonneg fun i _ => mix_nn hx i (b i)

theorem table_total (M : Menu S E A J) (x : E → ℝ) (a : S → A) :
    ∑ b, M.tableProb x a b = 1 := by
  unfold tableProb
  rw [←Fintype.prod_sum (M.menuProb x a)]
  simp [mix_total]

theorem table_mix (M : Menu S E A J) (x : E → ℝ) (a : S → A) (e : E) :
    M.mixture x a e = ∑ b, M.tableProb x a b * M.select b e := by
  let f (i : S) (u : A) := M.menuProb x a i u *
    (if i=M.src e then (if u=M.plan e then M.p e else 0) else 1)
  have hy : (∏ i, ∑ u, f i u) = M.mixture x a e := by
    rw [prod_eq_single (M.src e)]
    · simp [f,mul_ite,mixture]
    · intro i _ hi
      simp [f,hi,mix_total]
    simp
  rw [←hy,Fintype.prod_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold f
  rw [prod_mul_distrib]
  simp [tableProb,select]

omit [Fintype A] in
theorem defaults (hx : x ∈ M.flows D) {b : S → A} (hb : 0 < M.tableProb x a b)
    (i : S) (hi : ¬outgoing M.toGraph D i) : b i = a i := by
  have hn : M.toGraph.out x i = 0 := by
    refine sum_eq_zero fun e _ => ?_
    split
    next he => exact hx.1.2 e fun hd => hi ⟨e,hd,he⟩
    rfl
  by_contra he
  exact hb.ne' (prod_eq_zero (mem_univ i) (by simp [menuProb,hn,Ne.symm he]))

theorem mix_entropy (hx : x ∈ M.flows D) (a : S → A) :
    (∑ e, x e * log (M.mixture x a e * M.toGraph.out x (M.src e) / x e)) = M.value x := by
  rw [M.conditional hx]
  refine sum_congr rfl fun e _ => ?_
  rcases (hx.1.1.1 e).eq_or_lt with hz|hh
  · simp [←hz]
  have hu := hh.trans_le (M.toGraph.le_out _ hx.1.1.1 e)
  rw [if_pos hh,mixture,menuProb,if_pos hu,div_mul_eq_mul_div,div_mul_cancel₀ _ hu.ne',mul_comm _ (M.p e)]

end RenewableSelfRevision.Supply.Menu
