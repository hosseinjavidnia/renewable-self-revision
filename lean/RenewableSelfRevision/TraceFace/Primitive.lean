import RenewableSelfRevision.Energy.Sobolev
import RenewableSelfRevision.Joint.Pressure

/-! Compact support allows us to integrate the L² derivative up to a
fixed shift that annihilates the amplitude. Testing against smooth
functions justifies the resulting almost-everywhere formula. -/
noncomputable section
namespace RenewableSelfRevision.TraceFace
open Set MeasureTheory Filter Topology Energy
open scoped Classical RealInnerProductSpace
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)} {γ : ℝ} (hg : Joint.Geometry G γ)
    (g : Trial G) (i : ι)

include hg

theorem support : supported G (g.diff i) := by
  let P := mask hg.compact.measurableSet
  have hp (s : ℝ) (hs : 0 ≤ s) : P ((coord i).S s g.amp) = (coord i).S s g.amp := by
    refine (mask_iff hg.compact.measurableSet _).mpr ?_
    filter_upwards [coord_ae i hs g.amp,g.support,ae_add (Pi.single i s) g.support]
      with x hx hf hd hn
    rw [hx]
    split_ifs with h
    · exact hd (fun h' => hn (hg.down _ h' _ h (le_add_of_nonneg_right (axis_nn i hs))))
    exact hf hn
  have ht := (coord i).grad_limit (g.deriv i)
  apply (mask_iff hg.compact.measurableSet _).mp
  refine tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp ht) (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s⁻¹ • ((coord i).S s g.amp - g.amp) = P (s⁻¹ • ((coord i).S s g.amp - g.amp))
  rw [map_smul,map_sub,hp s (le_of_lt hs),(mask_iff hg.compact.measurableSet _).mpr g.support]

theorem far : (coord i).S 2 g.amp = 0 := by
  apply Lp.ext
  filter_upwards [coord_ae i (show (0:ℝ) ≤ 2 by norm_num) g.amp,g.support,
    ae_add (Pi.single i 2) g.support,Lp.coeFn_zero ℝ 2 (volume : Measure (ι → ℝ))]
      with x hx hf hd hz
  rw [hx,hz]
  split_ifs with h
  · apply hd
    intro hm
    have hc := hg.cap _ hm i
    simp only [Pi.add_apply,Pi.single_eq_same] at hc
    linarith [show 0 ≤ x i from h i]
  exact hf (fun hm => h (hg.nn _ hm))

def sweep (g : Trial G) (i : ι) (s : ℝ) (x : ι → ℝ) := g.diff i (x+Pi.single i s)

theorem integrable_sweep :
    Integrable (Function.uncurry (sweep g i))
      ((volume.restrict (Ioc (0:ℝ) 2)).prod volume) := by
  have hd := integrable_cut _ (support hg g i) hg.compact
  have hc : Continuous (fun z : ℝ × (ι → ℝ) => z.2 + Pi.single i z.1) :=
    continuous_snd.add ((single_cont i).comp continuous_fst)
  apply (integrable_prod_iff (((Lp.stronglyMeasurable (g.diff i)).comp_measurable
    hc.measurable).aestronglyMeasurable)).mpr
  refine ⟨Eventually.of_forall (fun s => hd.comp_add_right (Pi.single i s)),?_⟩
  apply (integrable_const (∫ x, ‖g.diff i x‖)).congr
  exact Eventually.of_forall fun s =>
    (integral_add_right_eq_self (μ:=volume) (fun x => ‖g.diff i x‖) (Pi.single i s)).symm

theorem pointwise :
    ∀ᵐ x : ι → ℝ ∂volume, 0 ≤ x →
      g.amp x = -(∫ s in (0:ℝ)..2, sweep g i s x) := by
  let F := fun x => ∫ s in Ioc (0:ℝ) 2, sweep g i s x
  have hi : Integrable F volume := (integrable_sweep hg g i).integral_prod_right
  have hf := integrable_cut _ g.support hg.compact
  have hz : ∀ᵐ x : ι → ℝ ∂volume, x ∈ orthant ι → g.amp x + F x = 0 := by
    apply orthant_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.add hi).locallyIntegrable.locallyIntegrableOn (orthant ι))
    intro φ h1 h2 h3
    have h : Test φ := ⟨h1,h2,h3⟩
    have hb := h2.exists_bound_of_continuous h1.continuous
    simp only [smul_eq_mul,Pi.add_apply,mul_add]
    rw [integral_add (hf.bdd_mul h1.continuous.aestronglyMeasurable hb)
      (hi.bdd_mul h1.continuous.aestronglyMeasurable hb),← against h]
    let L := innerSL ℝ (testVec h)
    have hL : (∫ s in (0:ℝ)..2, L ((coord i).S s (g.diff i))) = -⟪testVec h,g.amp⟫ := by
      rw [L.intervalIntegral_comp_comm (((coord i).cont (g.diff i)).intervalIntegrable ..)]
      change L ((coord i).prim 2 (g.diff i)) = _
      rw [g.deriv i 2 (by norm_num),far hg g i,zero_sub,map_neg]
      rfl
    have he : (∫ x, φ x * F x) = ∫ s in (0:ℝ)..2, L ((coord i).S s (g.diff i)) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hp := (integrable_sweep hg g i).bdd_mul
        (f:=fun z => φ z.2) (h1.continuous.comp continuous_snd).aestronglyMeasurable
        ⟨hb.choose,fun z => hb.choose_spec z.2⟩
      have hw := integral_integral_swap (f:=fun s x => φ x * sweep g i s x) hp
      simp only [integral_const_mul] at hw
      refine hw.symm.trans ?_
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change _ = ⟪testVec h,(coord i).S s (g.diff i)⟫
      rw [against]
      apply integral_congr_ae
      filter_upwards [coord_ae i hs.1.le (g.diff i)] with x hx
      by_cases hn : φ x = 0
      · simp [hn]
      have h0 := h3 (subset_tsupport φ hn)
      rw [hx,if_pos (show 0 ≤ x from fun j => (h0 j).le)]
      rfl
    rw [he,hL,add_neg_cancel]
  have hn : ∀ᵐ x : ι → ℝ ∂volume, ∀ j, x j ≠ 0 :=
    ae_all_iff.mpr fun j => Measure.ae_eval_ne (fun _ : ι => (volume : Measure ℝ)) j 0
  filter_upwards [hz,hn] with x hx h1 hq
  rw [intervalIntegral.integral_of_le (by norm_num)]
  exact eq_neg_of_add_eq_zero_left (hx fun j => lt_of_le_of_ne (hq j) (h1 j).symm)

end RenewableSelfRevision.TraceFace
