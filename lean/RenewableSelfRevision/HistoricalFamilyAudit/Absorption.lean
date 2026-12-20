import RenewableSelfRevision.HistoricalFamilyAudit.Resolvent

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Resolvent
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics HistoricalTransitionAudit Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S : Type} [Fintype S] {G : Matrix S S ℝ} {a : ℝ}

/-- Reachability of any killing row by off-diagonal positive rates. -/
def route (G : Matrix S S ℝ) (i : S) :=
  ∃ k, (∑ j,G k j) < 0 ∧ Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < G i j) i k

theorem discrete (ha : 0 < a) (hp : Subkernel (Step G a)) (i : S) (h : route G i) :
    ∃ n : ℕ, ∑ j,(Step G a ^ n) i j < 1 := by
  obtain ⟨k,hk,h⟩ := h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨1,?_⟩
    rw [pow_one]
    simp only [Step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum]
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (inv_pos.mpr ha) hk)).trans_le
      (Subkernel.id.rows k)
  | @head i j hij _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    rw [pow_succ']
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    apply lt_of_lt_of_le _ (hp.rows i)
    apply sum_lt_sum
    · intro l _
      rw [←mul_sum]
      exact mul_le_of_le_one_right (hp.nn i l) ((hp.pow n).rows l)
    · refine ⟨j,mem_univ _,?_⟩
      rw [←mul_sum]
      apply mul_lt_of_lt_one_right _ hn
      rw [Step,Matrix.add_apply,Matrix.one_apply,if_neg hij.1,zero_add,
        Matrix.smul_apply,smul_eq_mul]
      exact mul_pos (inv_pos.mpr ha) hij.2

theorem strict (hk : Killed G) (i : S) (h : route G i) (T : ℝ) (ht : 0 < T) :
    ∑ j,flow G T i j < 1 := by
  let c := ‖G‖+1
  have hc : 0 < c := by unfold c; positivity
  have hp := hk.uniform hc (fun i => (diagonal_le G i).trans (lt_add_one _).le)
  obtain ⟨n,hn⟩ := discrete hc hp i h
  let f := Flux.row (fun _ : S => 1) i
  have hf (M : Matrix S S ℝ) : f M = ∑ j,M i j := by
    change (∑ j,M i j * 1) = _
    simp
  have hh : HasSum (fun n => poisson (c*T) n * ∑ j,(Step G c ^ n) i j) (∑ j,flow G T i j) := by
    rw [← hf]
    exact ((uniformization G hc T).map f f.continuous).congr_fun (fun k => by
      rw [Function.comp_apply,map_smul,smul_eq_mul,hf])
  refine hasSum_lt (i:=n) (fun k => ?_) ?_ hh (poisson_sum (c*T))
  · exact mul_le_of_le_one_right (poisson_nn (by positivity) k) ((hp.pow k).rows i)
  · exact mul_lt_of_lt_one_right (by unfold poisson; positivity) hn

/-- Finite graph-level test suffices at every positive time. -/
theorem contracts (hk : Killed G) (h : ∀ i,route G i) {T : ℝ} (ht : 0 < T) :
    ‖flow G T‖ < 1 := by
  rw [Matrix.linfty_opNorm_def]
  change ((↑(_ : ℝ≥0)) : ℝ) < ((↑(1 : ℝ≥0)) : ℝ)
  rw [NNReal.coe_lt_coe,Finset.sup_lt_iff (by exact zero_lt_one)]
  intro i _
  rw [←NNReal.coe_lt_coe,NNReal.coe_sum,NNReal.coe_one]
  simpa only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg
    ((hk.subkernel ht.le).nn _ _)] using strict hk i (h i) T ht

end RenewableSelfRevision.HistoricalFamilyAudit.Resolvent
