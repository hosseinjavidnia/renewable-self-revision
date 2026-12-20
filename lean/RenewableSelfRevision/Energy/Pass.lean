import RenewableSelfRevision.Energy.StepCost
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace Classical

variable {ι I : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {l : Filter I} {K : ℝ} {v : ι → ℝ} (m : ι → ℝ)
  {f : I → Space ι} {g : Space ι} {h b : I → ℝ}

theorem bounded_mesh (hv : ∀ i, 0 < v i)
    (ht : Tendsto h l (𝓝[>] 0)) (hb : Tendsto b l (𝓝 K))
    (hf : ∀ᶠ i in l, ‖f i‖ = 1) (hs : ∀ᶠ i in l, discrete v m (h i) (f i) ≤ b i) :
    ∃ C, ∀ᶠ i in l, ∀ j, ‖gradients (h i) (f i) j‖ ≤ C := by
  obtain ⟨A,hA⟩ := coercive m hv
  obtain ⟨C,hC⟩ := bounded_derivs hv (2*(K+1+A))
  refine ⟨C,?_⟩
  filter_upwards [ht.eventually hA,hb.eventually_lt_const (lt_add_one _),hf,hs] with i ha hu hn he
  exact hC _ (by linarith [ha _ hn])

theorem mesh_ultra (hG : MeasurableSet G) (hv : ∀ i, 0 < v i) (l : Ultrafilter I)
    (ht : Tendsto h l (𝓝[>] 0)) (hb : Tendsto b l (𝓝 K))
    (hx : Tendsto f l (𝓝 g))
    (hf : ∀ᶠ i in (l : Filter I), ‖f i‖ = 1 ∧ supported G (f i) ∧ 0 ≤ f i)
    (hs : ∀ᶠ i in (l : Filter I), discrete v m (h i) (f i) ≤ b i) :
    ∃ u : Trial G, u.amp = g ∧ bill v m u ≤ K := by
  obtain ⟨C,hC⟩ := bounded_mesh m hv ht hb (hf.mono fun _ h' => h'.1) hs
  choose d hd _ hw using fun j => (coord j).compact l ht hx
    (M:=C) (hC.mono fun _ h' => h' j)
  have hn : ‖g‖ = 1 := tendsto_nhds_unique hx.norm
    (tendsto_const_nhds.congr' (hf.mono fun _ h' => h'.1.symm))
  have hg : supported G g := by
    rw [← mask_iff hG]
    exact tendsto_nhds_unique (((mask hG).continuous.tendsto _).comp hx)
      (hx.congr' (hf.mono fun _ h' => ((mask_iff hG _).mpr h'.2.1).symm))
  let u : Trial G := ⟨g,d,hg,hn,ge_of_tendsto hx (hf.mono fun _ h' => h'.2.2),hd⟩
  refine ⟨u,rfl,?_⟩
  have he : Tendsto (fun i => ∑ j, charge v m (h i) j * strips (h i) (f i) j) l
      (𝓝 ((∑ j, m j * surface u j) / 2)) := by
    rw [Finset.sum_div]
    refine tendsto_finset_sum _ (fun j _ => ?_)
    rw [show m j * surface u j / 2 = m j/2 * surface u j by ring]
    exact ((quote m hv j).comp ht).mul ((coord j).strip_weak ht hx (hw j)
      (hC.mono fun _ h' => h' j))
  rw [bill,← le_sub_iff_add_le]
  exact weak_energy hv (d:=fun i => gradients (h i) (f i)) hw (hb.sub he)
    (hs.mono fun _ h' => le_sub_iff_add_le.mpr h')

theorem mesh_pass [l.NeBot] (hG : MeasurableSet G) (hv : ∀ i, 0 < v i)
    (ht : Tendsto h l (𝓝[>] 0)) (hb : Tendsto b l (𝓝 K))
    (hx : Tendsto f l (𝓝 g))
    (hf : ∀ᶠ i in l, ‖f i‖ = 1 ∧ supported G (f i) ∧ 0 ≤ f i)
    (hs : ∀ᶠ i in l, discrete v m (h i) (f i) ≤ b i) :
    ∃ u : Trial G, u.amp = g ∧ bill v m u ≤ K := by
  have hh := Ultrafilter.of_le l
  exact mesh_ultra m hG hv (Ultrafilter.of l) (ht.mono_left hh)
    (hb.mono_left hh) (hx.mono_left hh) (hf.filter_mono hh) (hs.filter_mono hh)

end RenewableSelfRevision.Energy
