import RenewableSelfRevision.Sensitivity.Routed

/-! Finite repricing leaves all physical operations and sources unchanged.
Stationary means on two distinct state types are compared by a relation
preserved on every positive edge. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real Transport
open scoped Topology Classical
variable {S Z A V : Type*} [Fintype A] [Fintype S] [Fintype Z]

section Coupling
variable (P : Law S A) (Q : Law Z A)
  (J : S → A → ℝ) (W : Z → A → ℝ) (o : S) (z : Z)
  (H : S → Z → Prop) (h0 : H o z)
  (hp : ∀ i j, H i j → ∀ a, P.p i a = Q.p j a)
  (hn : ∀ i j, H i j → ∀ a, 0 < P.p i a → H (P.dest i a) (Q.dest j a))
  (hw : ∀ i j, H i j → ∀ a, J i a = W j a)

include h0 hp hn hw in
theorem related_le : mean J o P ≤ mean W z Q := by
  let f := P.solve o (P.row J)
  let g := Q.solve z (Q.row W)
  let pairs := univ.filter (fun ij : S × Z => H ij.1 ij.2)
  have he : pairs.Nonempty := ⟨(o,z),mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  obtain ⟨⟨i,j⟩,hij,hm⟩ := exists_max_image pairs (fun ij => f ij.1 - g ij.2) he
  have hh : H i j := (mem_filter.mp hij).2
  have hv : P.avg f i - Q.avg g j ≤ f i - g j := by
    rw [avg,avg,← sum_sub_distrib]
    refine le_trans ?_ (P.const_avg (f i-g j) i).le
    apply sum_le_sum
    intro a _
    rw [←hp i j hh a,←mul_sub]
    rcases (P.nn i a).eq_or_lt with hz|ha
    · simp [←hz]
    exact mul_le_mul_of_nonneg_left (hm (P.dest i a,Q.dest j a)
      (mem_filter.mpr ⟨mem_univ _,hn i j hh a ha⟩)) ha.le
  have hr : P.row J i = Q.row W j := by
    simp only [row,hp i j hh,hw i j hh]
  have h1 : f i - P.avg f i = P.row J i - mean J o P := P.poisson o (P.row J) i
  have h2 : g j - Q.avg g j = Q.row W j - mean W z Q := Q.poisson z (Q.row W) j
  linarith

include h0 hp hn hw in
theorem related_mean : mean J o P = mean W z Q :=
  le_antisymm (related_le P Q J W o z H h0 hp hn hw)
    (related_le Q P W J z o (fun j i => H i j) h0
      (fun j i hh a => (hp i j hh a).symm)
      (fun j i hh a ha => hn i j hh a (by rwa [hp i j hh]))
      (fun j i hh a => (hw i j hh a).symm))

end Coupling

variable [Nonempty S] (M : Block S A) (J : S → A → ℝ) (t : ℝ)
  (R : Routes M.eigen.law V)

theorem support_price (i : S) (a : A) :
    0 < (M.tilt J t).eigen.law.p i a ↔ 0 < M.eigen.law.p i a := by
  change 0 < (M.tilt J t).eigen.q i a ↔ 0 < M.eigen.q i a
  rw [Eigen.q_pos,Eigen.q_pos]
  exact mul_pos_iff_of_pos_right (exp_pos _)

def reprice : Routes (M.tilt J t).eigen.law V where
  use := R.use
  prev := R.prev
  load := R.load
  inject := fun i a h => R.inject i a ((support_price M J t i a).mp h)
  nn := R.nn

theorem reprice_source (i : S) (v : V) (x : ℝ) :
    (reprice M J t R).FromSource i v x ↔ R.FromSource i v x := by
  constructor
  · intro h
    induction h with
    | birth i a v hp hv =>
      exact .birth i a v ((support_price M J t i a).mp hp) hv
    | carry i a u v x hp hv _ ih =>
      exact .carry i a u v x ((support_price M J t i a).mp hp) hv ih
  · intro h
    induction h with
    | birth i a v hp hv =>
      exact .birth i a v ((support_price M J t i a).mpr hp) hv
    | carry i a u v x hp hv _ ih =>
      exact .carry i a u v x ((support_price M J t i a).mpr hp) hv ih

theorem reprice_cut : (reprice M J t R).Cut ↔ R.Cut := by
  simp only [Routes.Cut,reprice_source,support_price]
  rfl

theorem reprice_label (i : S) (v : V) :
    (reprice M J t R).replaced i v ↔ R.replaced i v := by
  simp only [Routes.replaced,reprice_source]

theorem reprice_paid (B : ℝ) (i : S) (x : V → ℝ) (w : List A) :
    (reprice M J t R).paid B i x w ↔ R.paid B i x w := by
  induction w generalizing i x with
  | nil => simp [Routes.paid]
  | cons a w ih => rw [Routes.paid,Routes.paid,ih]; rfl

theorem reprice_full (o : S) : full o (reprice M J t R) = full o R :=
  funext fun B => funext fun w => propext (reprice_paid M J t R B o _ w)

end RenewableSelfRevision.Sensitivity
