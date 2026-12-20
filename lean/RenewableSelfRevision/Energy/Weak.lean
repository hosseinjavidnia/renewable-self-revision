import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Compactness for a bounded derivative along any fixed ultrafilter. One
filter can therefore be used in every coordinate at once. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {l : Filter I} {u v : I → H} {x y : H} {M : ℝ}

def Weak (u : I → H) (l : Filter I) (x : H) :=
  ∀ y, Tendsto (fun i => ⟪u i,y⟫) l (𝓝 ⟪x,y⟫)

theorem weak_ball (f : Ultrafilter I) (h : ∀ᶠ i in (f : Filter I), ‖u i‖ ≤ M) :
    ∃ x, ‖x‖ ≤ M ∧ Weak u f x := by
  let z : I → WeakDual ℝ H := fun i =>
    StrongDual.toWeakDual (toDual ℝ H (u i))
  have hc := WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ H) M
  obtain ⟨p,hp,ht⟩ := hc.ultrafilter_le_nhds (f.map z) (by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    filter_upwards [h] with i hi
    change toDual ℝ H (u i) ∈ Metric.closedBall 0 M
    simpa using hi)
  have he : Tendsto z f (𝓝 p) := by
    rwa [Ultrafilter.coe_map] at ht
  refine ⟨(toDual ℝ H).symm p.toStrongDual,?_,fun y => ?_⟩
  · have hh : p.toStrongDual ∈ Metric.closedBall 0 M := hp
    simpa using hh
  · rw [toDual_symm_apply]
    exact ((WeakDual.eval_continuous y).tendsto _).comp he

theorem Weak.map (h : Weak u l x) (A : H →L[ℝ] H) :
    Weak (fun i => A (u i)) l (A x) := by
  intro z
  simp_rw [← A.adjoint_inner_right]
  exact h _

omit [CompleteSpace H] in
theorem Weak.unique [l.NeBot] (h : Weak u l x) (h' : Tendsto u l (𝓝 y)) : x = y := by
  apply ext_inner_right ℝ
  intro z
  exact tendsto_nhds_unique (h z) (h'.inner tendsto_const_nhds)

omit [CompleteSpace H] in
theorem Weak.innerStrong (h : Weak u l x) (hh : ∀ᶠ i in l, ‖u i‖ ≤ M)
    (hy : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => ⟪u i,v i⟫) l (𝓝 ⟪x,y⟫) := by
  have ht : Tendsto (fun i => M * ‖v i - y‖) l (𝓝 0) := by
    simpa using (hy.sub_const y).norm.const_mul M
  have ha : Tendsto (fun i => ⟪u i,v i-y⟫) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hh] with i hi
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  simp_rw [inner_sub_right] at ha
  simpa only [sub_add_cancel,zero_add] using ha.add (h y)

omit [CompleteSpace H] in
theorem Weak.lower [l.NeBot] {a : I → ℝ} {c : ℝ} (h : Weak u l x)
    (ha : Tendsto a l (𝓝 c)) (hh : ∀ᶠ i in l, ‖u i‖^2 ≤ a i) :
    ‖x‖^2 ≤ c := by
  have hc := ((h x).const_mul 2).sub_const (‖x‖^2)
  rw [real_inner_self_eq_norm_sq] at hc
  suffices 2 * ‖x‖ ^ 2 - ‖x‖ ^ 2 ≤ c by linarith
  refine le_of_tendsto_of_tendsto hc ha ?_
  filter_upwards [hh] with i hi
  have he := sq_nonneg ‖u i-x‖
  rw [norm_sub_sq_real] at he
  linarith
end RenewableSelfRevision.Energy
