import RenewableSelfRevision.TraceFace.Theorem

/-! A weak integration-by-parts identity. Compact support enters only
through the line segment [0,1]. -/
noncomputable section
namespace RenewableSelfRevision.Placement
open Set MeasureTheory Filter Energy TraceFace
open scoped Classical RealInnerProductSpace

theorem ray {d f h k : ℝ → ℝ} (hd : Integrable d volume)
    (hs : ∀ᵐ r ∂volume, r ∉ Icc (0:ℝ) 1 → d r = 0)
    (hf : ∀ᵐ r ∂volume, 0 ≤ r → f r = tail d r)
    (hz : ∀ᵐ r ∂volume, r ∉ Icc (0:ℝ) 1 → f r = 0)
    (hk : Continuous k) (hh : ∀ r, HasDerivAt h (k r) r) (h0 : h 0 = 0) :
    (∫ r, h r * d r) = -(∫ r, k r * f r) := by
  let c := (Icc (0:ℝ) 1).indicator k
  let H := {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => c z.1 * d z.2)
  have hc : Integrable c volume := hk.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hi : Integrable H (volume.prod volume) :=
    (hc.mul_prod hd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hu (r : ℝ) : (∫ s, H (r,s)) = c r * ∫ s in Ioi r, d s := by
    rw [← integral_const_mul,← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp [H,Set.indicator])
  have hl (s : ℝ) : (∫ r, H (r,s)) = (∫ r in Iic s, c r) * d s := by
    rw [integral_Iic_eq_integral_Iio,← integral_mul_const,← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (Eventually.of_forall fun r => by simp [H,Set.indicator])
  calc
    _ = ∫ s, ∫ r, H (r,s) := by
      apply integral_congr_ae
      filter_upwards [hs] with s h'
      rw [hl]
      by_cases h : s ∈ Icc (0:ℝ) 1
      · have he : Iic s ∩ Icc (0:ℝ) 1 = Icc 0 s := by
          ext x
          exact ⟨fun ⟨a,b,c⟩ => ⟨b,a⟩,fun ⟨a,b⟩ => ⟨b,a,b.trans h.2⟩⟩
        unfold c
        rw [setIntegral_indicator measurableSet_Icc,he,integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le h.1,intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r _ => hh r) (hk.intervalIntegrable ..),h0,sub_zero]
      rw [h' h,mul_zero,mul_zero]
    _ = ∫ r, ∫ s, H (r,s) := (integral_prod_symm H hi).symm.trans (integral_prod H hi)
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hf,hz] with r h1 h2
      rw [hu]
      by_cases h : r ∈ Icc (0:ℝ) 1
      · simp [c,h,h1 h.1,tail]
      simp [c,h,h2 h]

variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)} {γ : ℝ} {u : (ι → ℝ) → ℝ}
    (hg : Joint.Geometry G γ) (g : Trial G) (i : ι)

theorem clip_mem (hG : IsCompact G) (hu : Continuous u) :
    MemLp (G.indicator u) 2 volume := by
  rw [memLp_indicator_iff_restrict hG.measurableSet,
    memLp_two_iff_integrable_sq hu.aestronglyMeasurable]
  exact (hu.pow 2).continuousOn.integrableOn_compact hG

def clip (hG : IsCompact G) (hu : Continuous u) : Space ι :=
  (clip_mem hG hu).toLp _

theorem clip_ae (hG : IsCompact G) (hu : Continuous u) :
    ⇑(clip hG hu) =ᵐ[volume] G.indicator u := (clip_mem hG hu).coeFn_toLp

theorem clip_support (hG : IsCompact G) (hu : Continuous u) :
    supported G (clip hG hu) := by
  filter_upwards [clip_ae hG hu] with x hx hn
  rw [hx,indicator_of_notMem hn]

include hg

theorem ray_slices {w : (ι → ℝ) → ℝ} (hu : Continuous u) (hw : Continuous w)
    (huw : ∀ y r, HasDerivAt (fun s => u (put i y s)) (w (put i y r)) r)
    (h0 : ∀ y, u (put i y 0) = 0) :
    ⟪clip hg.compact hu,g.diff i⟫ = -⟪clip hg.compact hw,g.amp⟫ := by
  rw [Energy.inner_eq,Energy.inner_eq]
  have hi : Integrable (fun x => clip hg.compact hu x * g.diff i x) volume :=
    (Lp.memLp (clip hg.compact hu)).integrable_mul (Lp.memLp (g.diff i))
  have hi' : Integrable (fun x => clip hg.compact hw x * g.amp x) volume :=
    (Lp.memLp (clip hg.compact hw)).integrable_mul (Lp.memLp g.amp)
  rw [split_integral i hi,split_integral i hi',← integral_neg]
  apply integral_congr_ae
  have hd := TraceFace.support hg g i
  filter_upwards [slice_ae i hd,slice_ae i g.support,lines hg g i,
    slice_ae i (clip_ae hg.compact hu),slice_ae i (clip_ae hg.compact hw),
    slice_int i (integrable_cut _ hd hg.compact)] with y h1 h2 hl h3 h4 h5
  have hc : ∀ r, put i y r ∈ G → r ∈ Icc (0:ℝ) 1 := fun r hr =>
    ⟨((put_nn i y r).mp (hg.nn _ hr)).2,by simpa using hg.cap _ hr i⟩
  have hs : ∀ᵐ r ∂volume, r ∉ Icc (0:ℝ) 1 → g.diff i (put i y r) = 0 :=
    h1.mono fun r h hn => h (mt (hc r) hn)
  have hz : ∀ᵐ r ∂volume, r ∉ Icc (0:ℝ) 1 → g.amp (put i y r) = 0 :=
    h2.mono fun r h hn => h (mt (hc r) hn)
  have hm : Continuous (fun r => put i y r) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j; simpa using (continuous_id : Continuous (fun r : ℝ => r))
    simp only [put_other i _ _ hj]
    exact continuous_const
  refine Eq.trans ?_ ((ray h5 hs hl.1.2 hz (hw.comp hm) (huw y) (h0 y)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [h1,h3] with r h h'
    by_cases hn : put i y r ∈ G
    · rw [h',indicator_of_mem hn]
    rw [h hn,mul_zero,mul_zero]
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [h2,h4] with r h h'
    by_cases hn : put i y r ∈ G
    · rw [h',indicator_of_mem hn]; rfl
    rw [h hn,mul_zero,mul_zero]

end RenewableSelfRevision.Placement
