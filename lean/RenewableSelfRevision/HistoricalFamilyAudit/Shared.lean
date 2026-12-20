import RenewableSelfRevision.HistoricalTransitionAudit.Offspring

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Shared
open MeasureTheory ProbabilityTheory Filter Set Finset Topology Real HistoricalTransitionAudit
open scoped ENNReal

def m (b : Bool) : ℝ := if b then 4 else 1/10
def majorant (b : Bool) : ℝ := if b then 142/100 else 57/100

theorem bad_mean :
    (m true+m false)/2=41/20 ∧ (1:ℝ)<41/20 ∧
    (log (m true)+log (m false))/2 = log (2/5)/2 ∧ log (2/5)/2<0 := by
  refine ⟨by norm_num [m],by norm_num,?_,div_neg_of_neg_of_pos (log_neg (by norm_num) (by norm_num)) (by norm_num)⟩
  rw [←log_mul (by norm_num [m] : m true ≠ 0) (by norm_num [m] : m false ≠ 0)]
  norm_num [m]

variable {Θ W : Type*} [MeasurableSpace Θ] [MeasurableSpace W]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Measure W} [IsProbabilityMeasure P]

def transform (ν : Measure Θ) (N : ℕ → Θ → ℕ) (n : ℕ) (z : ℝ) :=
  ∫ w,(1-z)^(N n w) ∂ν

omit [IsProbabilityMeasure ν] in
/-- All members of generation n share the same mean. Conditional on the
environment, the new variables of that generation are independent Poisson draws. -/
theorem poisson {α : Type*} [MeasurableSpace α] {ξ : Measure α} [IsProbabilityMeasure ξ]
    (N : ℕ → Θ → ℕ) (e : ℕ → Bool) (n : ℕ)
    (Y : ∀ k : ℕ, Fin k → α → ℕ)
    (hm : ∀ k i,Measurable (Y k i)) (hi : ∀ k,iIndepFun (Y k) ξ)
    (hl : ∀ k i j,(ξ.map (Y k i)).real {j}=Predictor.poisson (m (e n)) j)
    (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (law : transform ν N (n+1) z =
      ∫ w, ∫ r,(1-z)^(∑ i,Y (N n w) i r) ∂ξ ∂ν) :
    transform ν N (n+1) z = transform ν N n (1-exp (m (e n)*(-z))) := by
  rw [law,transform]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  let k := N n w
  simp_rw [←Finset.prod_pow_eq_pow_sum]
  rw [(hi k).integral_fun_prod_comp (f:=fun _ j => (1-z)^j)
    (fun i => (hm k i).aemeasurable)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable)]
  have he (i : Fin k) := Tree.oneParent _ (hm k i) _ z hz (hl k i)
  simp_rw [he]
  simp [k]

theorem conditional (N : ℕ → Θ → ℕ) (e : ℕ → Bool) (h0 : ∀ w,N 0 w=1)
    (h : ∀ n z,z ∈ Set.Icc (0:ℝ) 1 →
      transform ν N (n+1) z = transform ν N n (1-exp (m (e n)*(-z)))) (n : ℕ)
    (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    1-transform ν N n z ≤ z*∏ i ∈ range n, m (e i) := by
  induction n generalizing z with
  | zero => simp [transform,h0]
  | succ n ih =>
    have hp : 0 ≤ m (e n) := by cases e n <;> norm_num [m]
    have hn := mul_nonpos_of_nonneg_of_nonpos hp (neg_nonpos.mpr hz.1)
    have hx : 1-exp (m (e n)*(-z)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (exp_le_one_iff.mpr hn),sub_le_self _ (exp_pos _).le⟩
    rw [h _ _ hz,prod_range_succ]
    refine (ih _ hx).trans ?_
    have he : 1-exp (m (e n)*(-z)) ≤ z*m (e n) := by linarith [add_one_le_exp (m (e n)*(-z))]
    have hpos : 0 ≤ ∏ i ∈ range n,m (e i) := by
      exact prod_nonneg (fun i _ => by cases e i <;> norm_num [m])
    exact (mul_le_mul_of_nonneg_right he hpos).trans_eq (by ring)

theorem bound (N : ℕ → Θ → ℕ) (e : ℕ → Bool) (h0 : ∀ w,N 0 w=1)
    (hm : ∀ j,Measurable (N j))
    (h : ∀ n z,z ∈ Set.Icc (0:ℝ) 1 →
      transform ν N (n+1) z = transform ν N n (1-exp (m (e n)*(-z)))) (n : ℕ) :
    ν.real {w | N n w≠0} ≤ ∏ i ∈ range n, majorant (e i) := by
  have hseen : MeasurableSet {w | N n w=0} := (hm n) (measurableSet_singleton 0)
  have hh := conditional N e h0 h n 1 ⟨zero_le_one,le_rfl⟩
  have hh' : transform ν N n 1 = ν.real {w | N n w=0} := by
    have hu : (fun w => ((1:ℝ)-1) ^ N n w) =
        {w | N n w = 0}.indicator (1 : Θ → ℝ) := by
      ext w
      by_cases hw : N n w=0 <;> simp [hw]
    rw [transform,hu]; exact integral_indicator_one hseen
  have hn : {w | N n w≠0} = {w | N n w=0}ᶜ := rfl
  rw [hh',one_mul] at hh
  let c := ∏ i ∈ range n, majorant (e i)
  by_cases hc : 1 ≤ c
  · exact measureReal_le_one.trans hc
  rw [hn,measureReal_compl hseen,measureReal_univ_eq_one]
  have hp : 0 ≤ c := prod_nonneg fun i _ => by cases e i <;> norm_num [majorant]
  have hi : ∏ i ∈ range n, m (e i) ≤ c^4 := by
    unfold c
    rw [←Finset.prod_pow]
    exact prod_le_prod (fun i _ => by cases e i <;> norm_num [m])
      (fun i _ => by cases e i <;> norm_num [m,majorant])
  exact hh.trans (hi.trans (pow_le_of_le_one hp (le_of_not_ge hc) (by norm_num)))

end RenewableSelfRevision.HistoricalFamilyAudit.Shared
