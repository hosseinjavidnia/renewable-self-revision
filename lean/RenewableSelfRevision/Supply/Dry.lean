import RenewableSelfRevision.Supply.Greedy
import RenewableSelfRevision.Supply.ResetRate

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E) {M : ℕ}

def dirac {X : Type} (i : X) (j : X) : ℝ := if i=j then 1 else 0
theorem dirac_nn {X : Type} (i : X) : 0 ≤ dirac i := fun j => by
  change 0 ≤ dirac i j
  unfold dirac
  split <;> simp
theorem dirac_id {X : Type} [Fintype X] (i : X) (v : X → ℝ) : dirac i ⬝ᵥ v = v i := by
  simp [dirac,dotProduct,ite_mul]

theorem greedy_exact (M : ℕ) (n : ℕ) (i : Site S M) :
    (D.apparatus M).chance 0 1 i (fun _ _ => active) n = survival (D.dry M) (dirac i) n := by
  rw [unmarked _ one_pos.le _ 0,survival,dirac_id]
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    rw [D.policy_step,pow_succ',←mulVec_mulVec,D.dry_eq]
    exact congrArg (D.apply M i (active i)) (funext ih)

theorem greedy_factor (M : ℕ) (i : Site S M) :
    Perron.Block.factor ((D.apparatus M).chance 0 1 i (fun _ _ => active)) =
      peak (D.dry M) (dirac i) := by
  rw [funext (D.greedy_exact M · i)]
  exact factor (D.dry_nn M) (dirac_nn i)

omit [Fintype S] in
theorem accessible (i j : S) : D.menu.toGraph.reaches i j := by
  obtain ⟨w,hw⟩ := D.irreducible.reach i j
  exact ⟨_,D.choose_walk hw⟩

theorem greedy_bound (o : S) (M : ℕ) (i : Site S M) :
    peak (D.dry M) (dirac i) ≤ D.menu.zeroCost o 0 := by
  rw [←D.greedy_factor]
  have hc : ∀ F, D.menu.Sector ((D.apparatus M).mode i) F → ∀ x ∈ D.menu.flows F,
      exp (D.menu.value x+0*quota 0 x) ≤ D.menu.zeroCost o 0 := by
    intro F hF x hx
    obtain ⟨r,hr,_⟩ := hF.enter
    have hh : D.menu.Sector o F := ⟨⟨r,hr,D.accessible ..⟩,hF.link,hF.full⟩
    rw [zero_mul,add_zero]
    exact (D.menu.zeroCost_is o 0).2 (Or.inr ⟨x,⟨⟨_,hh,hx⟩,Menu.quota_zero _⟩,rfl⟩)
  simpa using upper_price (D.menu.zeroCost_nn o 0) le_rfl hc 1 (fun _ _ => active)

theorem dry_bound (o : S) (M : ℕ) : rho (D.dry M) ≤ D.menu.zeroCost o 0 := by
  rcases (peak_spec (D.dry M) 1).1 with hz|⟨j,_,he⟩
  · exact hz.trans_le (D.menu.zeroCost_nn ..)
  have hj : Sparse.active (D.dry M) (dirac j) j := ⟨j,by simp [dirac],.refl⟩
  exact he.symm.trans_le ((root_le hj).trans (D.greedy_bound o M j))

theorem policy_factor (M : ℕ) (i : Site S M) (strategy : ℕ → ℕ → Site S M → Bool) :
    Perron.Block.factor ((D.apparatus M).chance 0 1 i strategy) ≤ peak (D.dry M) (dirac i) := by
  rw [←D.greedy_factor]
  refine limsup_le_limsup (Eventually.of_forall fun n => rpow_le_rpow chance_nn ?_ (by positivity))
    (isCoboundedUnder_le_of_eventually_le (x:=0) _ ?_) (roots_bounded ..)
  · rw [D.greedy_exact,survival,dirac_id,unmarked _ one_pos.le _ 0]
    exact D.policy_le ..
  exact Eventually.of_forall fun n => rpow_nonneg (chance_nn (L:=D.apparatus M)
    (strategy:=strategy) (q:=0) (ε:=1) (i:=i) (n:=n)) _

theorem dry_formula (o : S) :
    IsLUB (Set.range (fun M => rho (D.dry M))) (D.menu.zeroCost o 0) := by
  refine ⟨Set.forall_mem_range.mpr (D.dry_bound o),?_⟩
  intro b hb
  rw [←Plant.balance_formula (D.realizes o) one_pos]
  apply ((D.models o).supremum 0 1).2
  rintro r (rfl|⟨l,rfl⟩)
  · exact (peak_nn (D.dry 0) 1).trans (hb (Set.mem_range_self 0))
  refine (D.policy_factor (2*l.1) (top _ o) ((D.models o).strategy l)).trans ?_
  apply le_trans _ (hb (Set.mem_range_self (2*l.1)))
  rcases (peak_spec (D.dry (2*l.1)) (dirac (top (2*l.1) o))).1 with hz|⟨j,_,he⟩
  · exact hz.trans_le (peak_nn _ _)
  exact he.symm.trans_le (root_le (Supply.full ..))

end RenewableSelfRevision.Supply.Drive
