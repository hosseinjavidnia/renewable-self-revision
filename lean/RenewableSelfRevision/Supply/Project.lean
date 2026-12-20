import RenewableSelfRevision.Supply.Drive

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E)
  {x : Bool × E → ℝ} {y : E → ℝ}

theorem choose_value (y : E → ℝ) : D.menu.value (choose y) = D.full.entropy y := by
  have hh (i : S) (u : Bool) : D.menu.rows.out (choose y) (i,u) =
      if u then D.full.out y i else 0 := by
    cases u <;> simp [menu,rows,choose,out,Fintype.sum_prod_type,full]
  rw [Menu.value,entropy,entropy,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [hh]
  simp [choose,rows,menu]

theorem projected_value (hx : D.menu.toGraph.Flow x) :
    D.menu.value x ≤ D.full.entropy (project x) -
      ∑ e, x (false,e) * (log (D.score e)-log D.b) := by
  have hy := D.project_flow hx
  let p (z : Bool × E) := D.full.prob (project x) z.2
  have hp (z) : 0 ≤ p z := D.full.prob_nn _ hy.simplex.1 _
  have hs (z) (hz : 0 < x z) : 0 < p z := by
    refine (D.full.prob_pos _ hy.simplex.1 _).mpr ?_
    obtain ⟨u,e⟩ := z
    cases u
    · exact add_pos_of_nonneg_of_pos (hx.simplex.1 _) hz
    exact add_pos_of_pos_of_nonneg hz (hx.simplex.1 _)
  have hr (i : S × Bool) : D.menu.rows.out p i ≤ 1 := by
    obtain ⟨i,u⟩ := i
    have hu := D.full.substochastic (project x) i
    cases u <;> simpa [rows,menu,out,Fintype.sum_prod_type,p,full] using hu
  refine (log_cost hx.simplex.1 hp hs hr).trans_eq ?_
  have he : D.full.entropy (project x) = D.full.objective (project x) :=
    (D.full.objective_eq _ hy.simplex.1).symm
  rw [he,objective,←sum_sub_distrib,Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  change x (true,e) * (log (D.p e * D.score e) - log (D.full.prob (project x) e)) +
      x (false,e) * (log (D.p e * D.b) - log (D.full.prob (project x) e)) =
      (x (true,e) + x (false,e)) * (log (D.p e * D.score e) - log (D.full.prob (project x) e)) - _
  rw [log_mul (D.pos e).ne' (D.blind.trans_le (D.score_bound e).1).ne',
    log_mul (D.pos e).ne' D.blind.ne']
  ring

omit [Fintype S] in
theorem penalty_nonnegative (hx : D.menu.toGraph.Flow x) (e : E) :
    0 ≤ x (false,e) * (log (D.score e)-log D.b) :=
  mul_nonneg (hx.simplex.1 _) (sub_nonneg.mpr (log_le_log D.blind (D.score_bound _).1))

theorem equality_material (hx : D.menu.toGraph.Flow x)
    (he : D.full.entropy (project x) ≤ D.menu.value x) :
    mean D.menu.material x () = ∑ e, project x e * D.drift e := by
  have hh : ∑ e, x (false,e) * (log (D.score e)-log D.b) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun e _ => D.penalty_nonnegative hx e)
    linarith only [he,D.projected_value hx]
  have hu := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun e _ => D.penalty_nonnegative hx e)).mp hh
  rw [mean,Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hf : (D.signal e).1 = true
  · have hs : log (D.score e)-log D.b ≠ 0 := by
      simp only [score,if_pos hf]
      exact (sub_pos.mpr (log_lt_log D.blind D.useful)).ne'
    have hz := (mul_eq_zero.mp (hu e (mem_univ _))).resolve_right hs
    simp [project,hz,material,menu,drift]
  simp [project,material,menu,drift,debit,offer,hf,add_mul]

variable [Nonempty S]

abbrev R := (D.full.block 0 D.irreducible).eigen.root
abbrev Q := D.full.shadow 0 D.irreducible
def intensity (o : S) := ∑ e, D.full.edgeFlow 0 D.irreducible o e * D.drift e

theorem intensity_formula (o : S) :
    D.intensity o = ∑ e, leftPrice D.full D.irreducible o (D.src e) *
      (D.p e * D.score e) * (D.full.block 0 D.irreducible).eigen.v (D.dst e) /
      D.R * D.drift e := by
  simp only [intensity,normalized]
  rfl

theorem intensity_derivative (o : S) :
    HasDerivAt ((D.full.block 0 D.irreducible).pressure (fun _ => D.drift)) (D.intensity o) 0 :=
  derivative D.full 0 D.irreducible o D.drift

theorem project_le (hx : D.menu.toGraph.Flow x) :
    D.menu.value x ≤ D.full.entropy (project x) ∧ D.full.entropy (project x) ≤ log D.R := by
  refine ⟨(D.projected_value hx).trans (sub_le_self _
    (sum_nonneg fun e _ => D.penalty_nonnegative hx e)),?_⟩
  simpa using D.full.upper_price 0 D.irreducible (D.project_flow hx)

theorem R_ge (o : S) : D.menu.zeroCost o 0 ≤ D.R := by
  rcases (D.menu.zeroCost_is o 0).1 with hz|⟨x,⟨⟨_,_,hx⟩,_⟩,he⟩
  · exact hz.trans_le (D.full.block _ _).eigen.pos.le
  obtain ⟨hu,hv⟩ := D.project_le (D.menu.flows_iff.mp hx).1
  exact he.symm.trans_le ((le_log_iff_exp_le (D.full.block 0 D.irreducible).eigen.pos).mp (hu.trans hv))

theorem criterion (o : S) : D.menu.zeroCost o 0 = D.R ↔ 0 ≤ D.intensity o := by
  constructor
  · intro hh
    rcases (D.menu.zeroCost_is o 0).1 with hz|⟨x,⟨⟨_,_,hx⟩,_⟩,he⟩
    · exact False.elim ((D.full.block 0 D.irreducible).eigen.pos.ne' (hh.symm.trans hz))
    have hu := D.menu.flows_iff.mp hx
    have hh' : D.menu.value x = log D.R := by rw [←hh,←he]; simp
    obtain ⟨hl,hr⟩ := D.project_le hu.1
    have hy : D.full.entropy (project x) + ∑ e, project x e * (0 : E → ℝ) e =
        log (D.full.block 0 D.irreducible).eigen.root := by
      simpa using le_antisymm hr (hh'.symm.trans_le hl)
    rw [intensity,←exact_stationary (D.project_flow hu.1) hy o,
      ←D.equality_material hu.1 (hr.trans_eq hh'.symm)]
    exact hu.2.1 _
  intro hh
  have ha := D.full.attaining 0 D.irreducible o
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,add_zero] at ha
  have hf := D.take_support (D.full.flow 0 D.irreducible o)
    (fun e => mul_pos (Markov.Law.weight_pos ..) (D.full.q_positive ..)) hh o
  apply le_antisymm (D.R_ge o)
  refine (D.menu.zeroCost_is o 0).2 (Or.inr ⟨_,⟨hf,Menu.quota_zero _⟩,?_⟩)
  dsimp only
  rw [choose_value,ha,exp_log (D.full.block 0 D.irreducible).eigen.pos]

end RenewableSelfRevision.Supply.Drive
