import RenewableSelfRevision.Boundary.Wait
import RenewableSelfRevision.Boundary.Distance

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Risk
open MeasureTheory Real Set Boundary.Clock Boundary.Distance

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {r H α : ℝ}

theorem close (μ : Measure Ω) [IsProbabilityMeasure μ] (hr : 0 ≤ r) (ht : 0 ≤ H)
    {u v : Ω × ℝ → X} (hu : Measurable u) (hv : Measurable v)
    (agree : ∀ x w, w ∈ quiet r H → u (x,w) = v (x,w)) :
    let m := μ.prod (timer r)
    tv (m.map u) (m.map v) ≤ 1 - exp (-(r*H)) ∧ 1-exp (-(r*H)) ≤ r*H := by
  refine ⟨?_,by linarith [add_one_le_exp (-(r*H))]⟩
  let s := (univ : Set Ω) ×ˢ quiet r H
  have hs : MeasurableSet s := MeasurableSet.univ.prod (quiet_measurable _ _)
  have hi : {w | u w ≠ v w} ⊆ sᶜ := fun x hx hh => hx (agree x.1 x.2 hh.2)
  apply (coupled _ _ hu hv rfl rfl).trans
  apply (measureReal_mono hi).trans
  unfold s at *
  rw [measureReal_compl hs,measureReal_univ_eq_one,padded _ hr ht,measureReal_univ_eq_one,one_mul]

variable (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem exact_visit (h : tv P Q ≤ 1-exp (-(r*H)))
    (A : Set X) (hm : MeasurableSet A) (hp : P.real A = 1-exp (-(r*H))) (hq : Q.real A = 0) :
    tv P Q = 1-exp (-(r*H)) := by
  apply le_antisymm h
  exact (by simpa [hp,hq] using (exact_event P Q).2 ⟨A,hm,rfl⟩)

theorem errors (f : Choice X) (h : tv P Q ≤ 1-exp (-(r*H))) :
    exp (-(r*H)) ≤ (1-∫ x, f.f x ∂P) + ∫ x, f.f x ∂Q := by
  have he := (upper P Q f).trans h
  unfold advantage at he
  linarith

theorem lower (f : Choice X) (hr : 0 < r) (h : tv P Q ≤ 1-exp (-(r*H)))
    (hp : (1-∫ x, f.f x ∂P) ≤ α) (hq : (∫ x, f.f x ∂Q) ≤ α) :
    0 < α ∧ log (1/(2*α))/r ≤ H := by
  have he := errors P Q f h
  have hw : exp (-(r*H)) ≤ 2*α := by linarith
  have hh : 0 < 2*α := (exp_pos _).trans_le hw
  refine ⟨by linarith,?_⟩
  rw [div_le_iff₀ hr,one_div,log_inv]
  linarith [(le_log_iff_exp_le hh).mpr hw]

variable (policy : I → Choice X)
def value := ⨆ i, ∫ x,(policy i).f x ∂P

theorem riskCap : BddAbove (range fun i => ∫ x,(policy i).f x ∂P) := by
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  have hh := integral_mono (integrable P (policy i)) (integrable_const (1:ℝ))
    (fun x => ((policy i).range x).2)
  simpa using hh

variable [Nonempty I]
theorem oneWay : value P policy - value Q policy ≤ tv P Q := by
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro i
  have hu := upper P Q (policy i)
  unfold advantage at hu
  exact (sub_le_iff_le_add.mp hu).trans (add_le_add le_rfl (le_ciSup (riskCap Q policy) i))

theorem reliability : |value P policy-value Q policy| ≤ tv P Q := by
  have hl := upper P Q (onSet (test Q P).compl)
  rw [scored,measureReal_compl (test Q P),measureReal_compl (test Q P),
    measureReal_univ_eq_one,measureReal_univ_eq_one] at hl
  have hh : tv Q P ≤ tv P Q := by unfold tv; unfold tv at hl; linarith
  exact abs_sub_le_iff.mpr ⟨oneWay _ _ _, (oneWay _ _ _).trans hh⟩

end RenewableSelfRevision.HistoricalBasal.Risk
