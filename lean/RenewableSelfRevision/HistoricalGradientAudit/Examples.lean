import RenewableSelfRevision.HistoricalGradientAudit.Transition
import RenewableSelfRevision.HistoricalGradientAudit.Realization

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit.Examples
open RenewableSelfRevision.Learning Module Real Finset Set
open scoped RealInnerProductSpace

theorem scalarCounter {g t α : ℝ} (hg : g ≠ 0) (hα : 0 < α) :
    let I := ContinuousLinearMap.id ℝ ℝ
    Projector I ∧ fraction I I g = 1 ∧
    HasDerivAt (fun x : ℝ => 1+x) 1 t ∧ HasDerivAt (fun x : ℝ => 1-x) (-1) t ∧
    HasDerivAt (fun x : ℝ => g*x) g t ∧
    0 < g*t-g*(t+(-α)*g) ∧
    ∀ x : ℝ, x ≠ 0 → 1+(t+x) < 1+t ∨ 1-(t+x) < 1-t := by
  refine ⟨⟨fun _ => rfl,fun _ _ => rfl⟩,div_self (sq_pos_of_pos (norm_pos_iff.mpr hg)).ne',
    (hasDerivAt_id' t).const_add (1:ℝ),?_,?_,?_,fun x hx =>
      (HistoricalFormation.competing hg t x hx).2⟩
  · simpa only [sub_eq_add_neg] using (hasDerivAt_id' t).neg.const_add (1:ℝ)
  · simpa using (hasDerivAt_id' t).const_mul g
  linarith [mul_pos hα (sq_pos_of_ne_zero hg)]

def J : V Bool →L[ℝ] V Unit :=
  (EuclideanSpace.proj false).smulRight (EuclideanSpace.single () (1:ℝ))

theorem firstCoord (x : V Bool) : J x () = x false := by
  simp [J,EuclideanSpace.single_apply]

theorem rankOne : finrank ℝ (LinearMap.range J.toLinearMap) = 1 := by
  have he : Function.Surjective J.toLinearMap := by
    intro y
    refine ⟨EuclideanSpace.single false (y ()),?_⟩
    ext i
    change J _ () = y ()
    rw [firstCoord]
    simp
  rw [LinearMap.range_eq_top.mpr he]
  simp [V]

theorem gap : ∃ γ, 0 < γ ∧ Gap J γ := by
  let f (i : Fin (finrank ℝ (V Bool))) := if 0 < magnitude J i then magnitude J i else 1
  have hd : 0 < finrank ℝ (V Bool) := by simp [V]
  let i : Fin (finrank ℝ (V Bool)) := ⟨0,hd⟩
  obtain ⟨k,_,hk⟩ := exists_min_image univ f ⟨i,mem_univ _⟩
  refine ⟨f k,by unfold f; split <;> first | assumption | norm_num,fun j hj => ?_⟩
  simpa only [f,if_pos hj] using hk j (mem_univ _)

theorem perfect : Ready J J 0 0 := by
  obtain ⟨γ,hg,hh⟩ := gap
  have he : ‖J-J‖ ≤ 0 := by simp
  exact ⟨he,learned he hh le_rfl (by simpa)⟩

theorem noSlack :
    Ready J J 0 0 ∧ finrank ℝ (LinearMap.range J.toLinearMap) = 1 ∧
    1 < finrank ℝ (V Bool) ∧
    ∃ (e m wp ws wI wR s dp install : ℝ),
      m+1*(2*(wp+ws))+(wI+wR) < e ∧ 1*2*dp < s ∧ 0 < install ∧ s-1*2*dp-install = 0 :=
  ⟨perfect,rankOne,by simp [V],2,0,0,0,1,0,1,0,1,by norm_num⟩

def nonlinear (x : V Bool) : ℝ := 1+x false+(x true)^2

theorem derivative : HasFDerivAt nonlinear ((EuclideanSpace.proj ()).comp J) 0 := by
  have hf : (EuclideanSpace.proj ()).comp J = EuclideanSpace.proj false := by
    exact ContinuousLinearMap.ext firstCoord
  rw [hf]
  let e (i : Bool) : V Bool →L[ℝ] ℝ := EuclideanSpace.proj i
  have ht := ((e false).hasFDerivAt (x:=0)).const_add (1:ℝ)
  have he := ht.add (((e true).hasFDerivAt (x:=0)).pow 2)
  simpa [nonlinear,e] using he

theorem nonlinearMove {t : ℝ} (ht : t ≠ 0) :
    let u := EuclideanSpace.single true t
    Ready J J 0 0 ∧ gate J 0 (row J ()) = 0 ∧ gate J 0 u = u ∧
    J u = 0 ∧ 0 < nonlinear u-nonlinear 0 ∧ nonlinear u-nonlinear 0 = ‖u‖^2 := by
  intro u
  have hu : J u = 0 := by
    ext i
    change J u () = 0
    rw [firstCoord]
    simp [u,EuclideanSpace.single_apply]
  have hg := perfect.2.2.1
  have hz : gate J 0 (row J ()) = 0 := by
    have hh := (trueFixed J _).mp (hg.fixed (row J ()))
    have he := hg.energy (row J ())
    rw [rowAction,hh] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  refine ⟨perfect,hz,(trueFixed _ _).mpr hu,hu,?_⟩
  simp [u,nonlinear,EuclideanSpace.single_apply,Real.norm_eq_abs,sq_pos_of_ne_zero ht]

end RenewableSelfRevision.HistoricalGradientAudit.Examples
