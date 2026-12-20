import RenewableSelfRevision.Energy.Distribution
import RenewableSelfRevision.Energy.Average

noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical ContDiff
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {f g : Space ι} {φ : (ι → ℝ) → ℝ} (i : ι) {t : ℝ}

theorem orthant_open : IsOpen (orthant ι) := by
  have he : orthant ι = ⋂ i : ι, (fun x : ι → ℝ => x i) ⁻¹' Ioi 0 := by
    ext; simp [orthant]
  rw [he]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j)

theorem test_zero (hf : supported (quadrant ι) f)
    (hz : ∀ φ : (ι → ℝ) → ℝ, ∀ h : Test φ, ⟪testVec h,f⟫ = 0) : f = 0 := by
  have hz' := orthant_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn (s:=orthant ι))
    (fun φ h1 h2 h3 => (against ⟨h1,h2,h3⟩ f).symm.trans (hz φ ⟨h1,h2,h3⟩))
  have he : ∀ᵐ x : ι → ℝ ∂volume, ∀ i, x i ≠ 0 :=
    ae_all_iff.mpr fun j => Measure.ae_eval_ne (fun _ : ι => (volume : Measure ℝ)) j 0
  apply Lp.ext
  filter_upwards [hz',he,hf,Lp.coeFn_zero ℝ 2 (volume : Measure (ι → ℝ))] with x hx h1 h2 h3
  rw [h3]
  by_cases hn : x ∈ quadrant ι
  · exact hx (fun j => lt_of_le_of_ne (hn j) (h1 j).symm)
  exact h2 hn

theorem mask_coord (ht : 0 ≤ t) (hf : supported (quadrant ι) f) :
    mask quadrant_meas ((coord i).S t f) = (coord i).S t f := by
  rw [coord_mask i ht hf,mask_join quadrant_meas _ quadrant_meas (Subset.refl _)]

theorem grad_support (hf : supported (quadrant ι) f) (hg : (coord i).Grad f g) :
    supported (quadrant ι) g := by
  have ht := (coord i).grad_limit hg
  apply (mask_iff quadrant_meas g).mp
  refine tendsto_nhds_unique ((mask quadrant_meas).continuous.continuousAt.tendsto.comp ht)
    (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  change (coord i).slope h f = mask quadrant_meas ((coord i).slope h f)
  change h⁻¹ • ((coord i).S h f - f) = mask quadrant_meas (h⁻¹ • ((coord i).S h f - f))
  rw [map_smul,map_sub,mask_coord i (le_of_lt hh) hf,(mask_iff quadrant_meas f).mpr hf]

theorem distribution_of_grad (hf : Integrable f volume) (hg : (coord i).Grad f g) :
    Distributional i f g := by
  intro φ h
  rw [← against h]
  have hu := (along_deriv i h hf 0).tendsto_slope_zero_right
  have hz : along i 0 φ = φ := by ext; simp [along]
  simp only [zero_add,hz] at hu
  refine tendsto_nhds_unique
    ((tendsto_const_nhds (x:=testVec h)).inner ((coord i).grad_limit hg)) (hu.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change _ = ⟪testVec h,s⁻¹ • ((coord i).S s f - f)⟫
  rw [real_inner_smul_right,inner_sub_right,pair_move i h f (le_of_lt hs),against]
  rfl

theorem test_antiderivative (hf : Integrable f volume) (hd : Distributional i f g)
    (ht : 0 ≤ t) (h : Test φ) :
    ⟪testVec h,(coord i).prim t g⟫ = ⟪testVec h,(coord i).S t f - f⟫ := by
  let L := innerSL ℝ (testVec h)
  let A := fun s => ∫ x, along i s φ x*f x
  have he (s : ℝ) (hs : s ∈ uIcc (0:ℝ) t) :
      HasDerivAt A (L ((coord i).S s g)) s := by
    have hs' := (uIcc_of_le ht ▸ hs : s ∈ Icc (0:ℝ) t).1
    change HasDerivAt A ⟪testVec h,(coord i).S s g⟫ s
    rw [pair_move i h g hs',hd _ (shift_test i h hs')]
    exact along_deriv i h hf s
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt he
    ((L.continuous.comp ((coord i).cont g)).intervalIntegrable ..)
  rw [L.intervalIntegral_comp_comm (((coord i).cont g).intervalIntegrable ..)] at hI
  rw [inner_sub_right,pair_move i h f ht,against h f]
  have hz : along i 0 φ = φ := by ext; simp [along]
  unfold A at hI
  rw [hz] at hI
  exact hI

theorem grad_of_distribution (hf : Integrable f volume) (h1 : supported (quadrant ι) f)
    (h2 : supported (quadrant ι) g) (hd : Distributional i f g) : (coord i).Grad f g := by
  intro t ht
  apply sub_eq_zero.mp
  apply test_zero
  · have hj : mask quadrant_meas ((coord i).prim t g) = (coord i).prim t g := by
      change mask quadrant_meas (∫ s in (0:ℝ)..t, (coord i).S s g) =
        ∫ s in (0:ℝ)..t, (coord i).S s g
      rw [← (mask quadrant_meas).intervalIntegral_comp_comm (((coord i).cont g).intervalIntegrable ..)]
      apply intervalIntegral.integral_congr
      intro s hs
      exact mask_coord i (uIcc_of_le ht ▸ hs : s ∈ Icc (0:ℝ) t).1 h2
    exact (mask_iff quadrant_meas _).mp (by
      rw [map_sub,map_sub,hj,mask_coord i ht h1,(mask_iff quadrant_meas _).mpr h1])
  intro φ h
  rw [inner_sub_right,test_antiderivative i hf hd ht h,sub_self]

theorem sobolev (hG : IsCompact G) (ho : G ⊆ quadrant ι) (hf : supported G f) :
    (coord i).Grad f g ↔ supported (quadrant ι) g ∧ Distributional i f g := by
  have hi := integrable_cut f hf hG
  exact ⟨fun h => ⟨grad_support i (hf.mono ho) h,distribution_of_grad i hi h⟩,
    fun h => grad_of_distribution i hi (hf.mono ho) h.1 h.2⟩

end RenewableSelfRevision.Energy
