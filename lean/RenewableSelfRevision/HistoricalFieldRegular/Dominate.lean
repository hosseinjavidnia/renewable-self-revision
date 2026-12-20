import RenewableSelfRevision.HistoricalFieldRegular.Growth
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [TopologicalSpace X] {f g : Form X ι}

theorem gauss {k : ℝ} (hk : 0 < k) : Integrable (fun y : ι → ℝ => exp (-k*size y)) := by
  simp only [size,Finset.mul_sum,exp_sum]
  exact Integrable.fintype_prod (f:=fun _ : ι => fun z : ℝ => exp (-k*z^2))
    (fun _ => integrable_exp_neg_mul_sq hk)

theorem Fast.unif (h : Fast f) : ∃ K : ℝ, ∀ z, |f z| ≤ K := by
  obtain ⟨k,hk,h'⟩ := h.dec
  obtain ⟨C,_,hb⟩ := h'.mono (show -k ≤ 0 by linarith)
  exact ⟨C,fun z => by simpa using hb z⟩

theorem Fast.envelope (h : Fast f) :
    ∃ H : (ι → ℝ) → ℝ, Integrable H ∧ ∀ x y, |f (x,y)| ≤ H y := by
  obtain ⟨k,hk,C,_,hb⟩ := h.dec
  exact ⟨_,(gauss hk).const_mul C,fun _ _ => hb _⟩

theorem Fast.section_int (h : Fast f) (x : X) : Integrable (fun y => f (x,y)) := by
  obtain ⟨H,hH,hb⟩ := h.envelope
  exact hH.mono' (h.cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hb x y)

variable [DecidableEq ι]
def D (i : ι) (f g : Form X ι) :=
  ∀ x y s, HasDerivAt (fun u => f (x,PDE.shift i u y)) (g (x,PDE.shift i s y)) s

theorem Fast.partial (h : Fast f) (u : Fast g) {i : ι} (hd : D i f g) (x : X) :
    PDE.Partial i (fun y => f (x,y)) (fun y => g (x,y)) := by
  refine ⟨h.cont.comp (continuous_const.prodMk continuous_id),h.section_int x,hd x,
    u.cont.comp (continuous_const.prodMk continuous_id),?_⟩
  obtain ⟨k,hk,C,hC,hb⟩ := u.dec
  refine ⟨_,(gauss (ι:=ι) (half_pos hk)).const_mul (C*exp (k*Fintype.card ι)),fun y s hs => ?_⟩
  have hh : size y/2 - Fintype.card ι ≤ size (PDE.shift i s y) := by
    have e : size y/2 - Fintype.card ι = ∑ j, (y j ^2/2 - 1) := by
      simp [Finset.sum_sub_distrib,Finset.sum_div,size]
    rw [e]
    refine Finset.sum_le_sum fun j _ => ?_
    have hp : |s| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hs
    by_cases hj : j = i
    · simp [PDE.shift,hj]
      nlinarith [sq_abs s,sq_nonneg (y i+2*s),abs_nonneg s]
    simp [PDE.shift,Pi.single_eq_of_ne hj]
    nlinarith [sq_nonneg (y j)]
  refine (hb (x,PDE.shift i s y)).trans ?_
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by dsimp only;nlinarith)) hC

end RenewableSelfRevision.HistoricalFieldRegular
