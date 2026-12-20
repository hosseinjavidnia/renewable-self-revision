import RenewableSelfRevision.Commit.Band
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor
namespace Axis
variable (B : Tank) {d m t : ℝ}
open NormedSpace

def a (j : Bool) : ℝ := if j then 0 else 1
def b (j : Bool) : ℝ := if j then 1 else 0
def curve (d t : ℝ) (j : Bool) (i : Fin 4) (x : ℝ) :=
  let D := arm B d (a j) (b j)
  response (readMargin D i) (D.Q+x • D.R) t

theorem at_zero (d t : ℝ) (j : Bool) (i : Fin 4) :
    curve B d t j i 0 = score B d t i := by
  simp only [curve,zero_smul,add_zero]
  rfl

theorem smooth (d t : ℝ) (j : Bool) (i : Fin 4) :
    ContDiff ℝ 3 (curve B d t j i) := by
  let D := arm B d (a j) (b j)
  have hc : ContDiff ℝ 3 (exp ℝ : Gen B.State → Gen B.State) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  have he : ContDiff ℝ 3 (fun x : ℝ => t • (D.Q+x • D.R)) := by fun_prop
  exact (readMargin D i).contDiff.comp (hc.comp he)

theorem instruments (hd : 0 ≤ d) (ht : 0 ≤ t) (j : Bool) (i : Fin 4)
    {x : ℝ} (hx : |x| ≤ 1) :
    ∃ D : Device, D.value = curve B d t j i x := by
  have hr : 0 ≤ 50+x*a j := by cases j <;>norm_num [a];linarith [(abs_le.mp hx).1]
  have hk : 0 ≤ 5+x*b j := by cases j <;>norm_num [b];linarith [(abs_le.mp hx).1]
  obtain ⟨hl,hh,hm⟩ := observation B hr hk zero_le_one hd zero_le_one ht (a j) (b j) i
  refine ⟨⟨B.State,inferInstance,_,B.values i,hl,hh⟩,hm.trans ?_⟩
  let L := readMargin (arm B d (a j) (b j)) i
  change response L (B.dynamics (50+x*a j) (5+x*b j) 1 d 1) t = _
  rw [B.affine]; rfl

theorem bound (t : ℝ) (ht : 0 < t) :
    ∃ M : ℕ, ∀ d ∈ Icc (0:ℝ) 1, ∀ j i, ∀ x : ℝ, |x| ≤ 1 →
      |iteratedDeriv 3 (curve B d t j i) x| ≤ M := by
  have hc : ContDiff ℝ ((3:ℕ) : WithTop ℕ∞) (exp ℝ : Gen B.State → Gen B.State) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  let K := iteratedFDeriv ℝ 3 (exp ℝ : Gen B.State → Gen B.State)
  have hd : Continuous K := hc.continuous_iteratedFDeriv le_rfl
  obtain ⟨C,h⟩ := (isCompact_closedBall (0 : Gen B.State) (130*t)).exists_bound_of_continuousOn
    hd.continuousOn
  obtain ⟨M,hm⟩ := exists_nat_gt (C*(t*2)^3)
  refine ⟨M,?_⟩
  intro d hw j i x hx
  let D := arm B d (a j) (b j)
  have hQ : ‖D.Q‖ ≤ 128 := by
    refine (B.op 50 5 1 d 1).trans ?_
    norm_num [Tank.ceiling,abs_of_nonneg hw.1];linarith [hw.2]
  have hR : ‖D.R‖ ≤ 2 := by
    refine (B.op (a j) (b j) 0 0 0).trans ?_
    cases j <;>norm_num [a,b,Tank.ceiling]
  have hz : t • (D.Q+x • D.R) ∈ Metric.closedBall (0 : Gen B.State) (130*t) := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le ..).trans ?_) ht.le
    rw [norm_smul,Real.norm_eq_abs]
    linarith [(mul_le_of_le_one_left (norm_nonneg D.R) hx)]
  have he := h _ hz
  have hC := (norm_nonneg _).trans he
  have hL : ‖readMargin D i‖ ≤ 1 := (read_bound D i).trans (B.readAtMost i)
  unfold curve
  rw [Latches.powers,← Real.norm_eq_abs]
  apply le_trans ((readMargin D i).le_of_opNorm_le hL _)
  rw [one_mul]
  have hv := (K (t • (D.Q+x • D.R))).le_opNorm (fun _ => t • D.R)
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht] at hv
  exact hv.trans ((mul_le_mul he (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hR ht.le) 3) (by positivity) hC).trans hm.le)

end Axis
end RenewableSelfRevision.Commit
