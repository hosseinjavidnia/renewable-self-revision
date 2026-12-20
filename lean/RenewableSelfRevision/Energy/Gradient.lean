import RenewableSelfRevision.Energy.Orbit
/-! An averaged translation identifies every bounded weak limit of
forward differences, including when both the mesh and the state vary. -/
noncomputable section
namespace RenewableSelfRevision.Energy.Orbit
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (U : Orbit H) {l : Filter I} {h : I → ℝ} {u : I → H} {x y : H} {M t : ℝ}

def Grad (x y : H) := ∀ t : ℝ, 0 ≤ t → U.prim t y = U.S t x - x

theorem avg_vary (hh : Tendsto h l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => U.avg (h i) (u i)) l (𝓝 x) := by
  have he : Tendsto (fun i => U.avg (h i) (u i-x)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => U.avg_bound _ _) ?_
    simpa using (hu.sub_const x).norm
  simp_rw [map_sub] at he
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using he.add ((U.avg_limit x).comp hh)

theorem grad_of_weak [l.NeBot] (hh : Tendsto h l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 x))
    (hw : Weak (fun i => U.slope (h i) (u i)) l y) : U.Grad x y := by
  intro t ht
  apply (hw.map (U.prim t)).unique
  refine Tendsto.congr' ?_ (U.avg_vary hh (((U.S t).continuous.tendsto _ |>.comp hu).sub hu))
  filter_upwards [hh.eventually self_mem_nhdsWithin] with i hi
  exact (U.slope_primitive ht (le_of_lt hi) _).symm

theorem grad_limit (hg : U.Grad x y) :
    Tendsto (fun h => U.slope h x) (𝓝[>] (0:ℝ)) (𝓝 y) := by
  refine Tendsto.congr' ?_ (U.avg_limit y)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [slope,avg,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,hg _ (le_of_lt ht)]

omit [CompleteSpace H] in
theorem slope_bound (hg : U.Grad x y) (ht : 0 < t) : ‖U.slope t x‖ ≤ ‖y‖ := by
  have hh := U.avg_bound t y
  simpa only [slope,avg,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,hg t ht.le] using hh

omit [CompleteSpace H] in
theorem bound (hg : U.Grad x y) (ht : 0 ≤ t) : ‖U.S t x-x‖ ≤ t*‖y‖ := by
  rw [← hg _ ht]
  simpa [abs_of_nonneg ht] using U.prim_bound t y

theorem grad_iff : U.Grad x y ↔
    Tendsto (fun h => U.slope h x) (𝓝[>] (0:ℝ)) (𝓝 y) := by
  refine ⟨U.grad_limit,fun h => ?_⟩
  exact U.grad_of_weak tendsto_id tendsto_const_nhds (fun _ => h.inner tendsto_const_nhds)

theorem grad_unique {z : H} (hy : U.Grad x y) (hz : U.Grad x z) : y = z :=
  tendsto_nhds_unique (U.grad_limit hy) (U.grad_limit hz)

theorem compact (f : Ultrafilter I) (hh : Tendsto h f (𝓝[>] 0)) (hu : Tendsto u f (𝓝 x))
    (hb : ∀ᶠ i in (f : Filter I), ‖U.slope (h i) (u i)‖ ≤ M) :
    ∃ y, U.Grad x y ∧ ‖y‖ ≤ M ∧ Weak (fun i => U.slope (h i) (u i)) f y := by
  obtain ⟨y,hy,hw⟩ := weak_ball f hb
  exact ⟨y,U.grad_of_weak hh hu hw,hy,hw⟩

theorem exists_grad (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖U.slope t x‖ ≤ M) :
    ∃ y, U.Grad x y ∧ ‖y‖ ≤ M := by
  let l := 𝓝[>] (0:ℝ)
  obtain ⟨y,hy,hw,_⟩ := U.compact (Ultrafilter.of l)
    (tendsto_id.mono_left (Ultrafilter.of_le l)) (u:=fun _ => x) tendsto_const_nhds
    (hb.filter_mono (Ultrafilter.of_le l))
  exact ⟨y,hy,hw⟩

theorem closed {v : I → H} (hu : Tendsto u l (𝓝 x)) (hw : Weak v l y) [l.NeBot]
    (hd : ∀ᶠ i in l, U.Grad (u i) (v i)) : U.Grad x y := by
  intro t ht
  apply (hw.map (U.prim t)).unique
  refine Tendsto.congr' ?_ (((U.S t).continuous.tendsto _ |>.comp hu).sub hu)
  exact hd.mono fun _ h' => (h' _ ht).symm
end RenewableSelfRevision.Energy.Orbit
