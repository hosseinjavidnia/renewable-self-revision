import RenewableSelfRevision.HistoricalFieldRegular.Dominate
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [TopologicalSpace X] {f g : Form X ι}

variable {b v : X → ι → ℝ} {M l U : ℝ} (hb : Continuous b) (hv : Continuous v)
    (hB : ∀ x j, |b x j| ≤ M) (hl : 0 < l) (hu : 0 < U)
    (hr : ∀ x j, v x j ∈ Icc l U)

def factor (b v z : ℝ) := (√(2*π*v))⁻¹ * exp (-(z-b)^2/(2*v))
def N (b v : X → ι → ℝ) (p : X × (ι → ℝ)) := ∏ j, factor (b p.1 j) (v p.1 j) (p.2 j)
omit [TopologicalSpace X] in
theorem agree (m : ι → Mode) (T : X → ℝ≥0) (p : X × (ι → ℝ)) :
    N b (fun x j => (m j).var (T x)) p =
      density m (T p.1) (b p.1) p.2 := rfl

include hl hu in
theorem factor_bound {a w : ℝ} (ha : |a| ≤ M) (hw : w ∈ Icc l U) (x : ℝ) :
    |factor a w x| ≤ ((√(2*π*l))⁻¹ * exp (M^2/(2*U))) * exp (-(1/(4*U))*x^2) := by
  have hw₀ := hl.trans_le hw.1
  unfold factor
  rw [abs_of_pos (by positivity),mul_assoc _ (exp _) (exp _),← exp_add]
  refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · gcongr; exact hw.1
  refine le_trans (b:= -(x-a)^2/(2*U)) ?_ ?_
  · rw [neg_div,neg_div,neg_le_neg_iff]
    gcongr;exact hw.2
  field_simp
  nlinarith [sq_abs a,abs_nonneg a,sq_nonneg (x-2*a)]

include hb hv hB hl hu hr in
theorem gaussian : Fast (N b v) := by
  constructor
  · have hp (p : X × (ι → ℝ)) (j : ι) : 0 < v p.1 j := hl.trans_le (hr _ _).1
    unfold N factor
    refine continuous_finset_prod _ fun j _ => ?_
    have h : Continuous (fun p : X × (ι → ℝ) => v p.1 j) := by fun_prop
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) (fun p => ?_))
      (Continuous.rexp (Continuous.div (by fun_prop) (by fun_prop) (fun p => ?_)))
    all_goals have := hp p j; positivity
  let c := (√(2*π*l))⁻¹ * exp (M^2/(2*U))
  refine ⟨1/(4*U),by positivity,c^Fintype.card ι,by unfold c;positivity,fun p => ?_⟩
  rw [N,Finset.abs_prod,size,Finset.mul_sum,exp_sum]
  have h := Finset.prod_le_prod (s:=Finset.univ)
    (fun j _ => abs_nonneg (factor (b p.1 j) (v p.1 j) (p.2 j)))
    (fun j _ => factor_bound hl hu (hB _ j) (hr _ j) (p.2 j))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,c,mul_pow] using h

end RenewableSelfRevision.HistoricalFieldRegular
