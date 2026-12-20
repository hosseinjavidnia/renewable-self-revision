import RenewableSelfRevision.WitnessAudit.Harris
noncomputable section
namespace RenewableSelfRevision.WitnessAudit
open MeasureTheory Set
open scoped ENNReal Classical

def piece (i : ℕ) := Ico (i:ℝ) (i+1)

theorem disjoint : Pairwise (Function.onFun Disjoint piece) := by
  have hh {i j : ℕ} (h : i < j) : Disjoint (piece i) (piece j) := by
    have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    exact disjoint_left.mpr fun _ hi hj => (not_lt.mpr (hu.trans hj.1)) hi.2
  exact fun _ _ he => (lt_or_gt_of_ne he).elim hh (fun h => (hh h).symm)

theorem shift_piece (f : ℝ → ℝ≥0∞) (n : ℕ) :
    (∫⁻ y in piece n, f y) = ∫⁻ y in Ico (0:ℝ) 1, f (y+n) := by
  unfold piece
  rw [←lintegral_indicator measurableSet_Ico,←lintegral_add_right_eq_self _ (n:ℝ),
    ←lintegral_indicator measurableSet_Ico]
  refine lintegral_congr fun x => ?_
  have he : x+n ∈ Ico (n:ℝ) (n+1) ↔ x ∈ Ico (0:ℝ) 1 := by
    simp only [mem_Ico]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Ico (0:ℝ) 1
  · rw [indicator_of_mem hx,indicator_of_mem (he.mpr hx)]
  rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mp hx)]

theorem full {A : Set ℝ} (ha : MeasurableSet A)
    (h : ∀ᵐ s ∂volume.restrict (Ico (0:ℝ) 1), ∀ k : ℕ, ∃ n > k, s+(n:ℝ) ∈ A) :
    volume (A ∩ Ici 0) = ⊤ := by
  let f := A.indicator (1 : ℝ → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator ha
  have hx : (∫⁻ s in Ico (0:ℝ) 1, ∑' n : ℕ, f (s+n)) = ⊤ := by
    have he : (fun s => ∑' n : ℕ, f (s+n)) =ᵐ[volume.restrict (Ico 0 1)] (fun _ => ⊤) := by
      filter_upwards [h] with s hs
      obtain ⟨φ,hφ,hp⟩ := Nat.exists_strictMono_subsequence hs
      apply top_unique
      have hh := ENNReal.tsum_comp_le_tsum_of_injective hφ.injective (fun n : ℕ => f (s+n))
      have hc (i : ℕ) : f (s+φ i) = 1 := indicator_of_mem (hp i) _
      simpa only [hc,ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] using hh
    rw [lintegral_congr_ae he,setLIntegral_const,Real.volume_Ico]
    simp
  have hm (n : ℕ) : Measurable (fun x : ℝ => f (x+n)) :=
    hf.comp (measurable_id.add measurable_const)
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)] at hx
  have hu : (⋃ n : ℕ, piece n) ⊆ Ici (0:ℝ) := by
    intro x h'
    obtain ⟨n,hn⟩ := mem_iUnion.mp h'
    exact (Nat.cast_nonneg n).trans hn.1
  rw [←Measure.restrict_apply ha,←lintegral_indicator_one ha]
  apply top_unique
  refine le_trans ?_ (lintegral_mono_set (μ:=volume) (f:=f) hu)
  rw [lintegral_iUnion (s:=piece) (fun _ => measurableSet_Ico) disjoint]
  simp_rw [shift_piece,hx]
  exact le_rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

theorem occupation (A : Ω → Set ℝ) (hm : MeasurableSet {z : Ω × ℝ | z.2 ∈ A z.1})
    (h : ∀ s ∈ Ico (0:ℝ) 1, ∀ k : ℕ, μ {w | ∀ n > k, s+(n:ℝ) ∉ A w} = 0) :
    ∀ᵐ w ∂μ, volume (A w ∩ Ici 0) = ⊤ := by
  let P := fun (w : Ω) (s : ℝ) => ∀ k : ℕ, ∃ n > k, s+(n:ℝ) ∈ A w
  have hp : MeasurableSet {z : Ω × ℝ | P z.1 z.2} := by
    unfold P
    simp only [setOf_forall,setOf_exists]
    refine .iInter fun k => .iUnion fun n => ?_
    have hb : MeasurableSet {z : Ω × ℝ | z.2+(n:ℝ) ∈ A z.1} :=
      (measurable_fst.prodMk (measurable_snd.add measurable_const)) hm
    by_cases hn : n > k <;> simp [hn,hb]
  have he : ∀ᵐ w ∂μ, ∀ᵐ s ∂volume.restrict (Ico 0 1), P w s := by
    apply (Measure.ae_ae_comm hp).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    refine ae_all_iff.mpr fun k => ae_iff.mpr ?_
    simpa only [not_exists,not_and] using h s hs k
  filter_upwards [he] with w hw
  exact full ((measurable_const.prodMk measurable_id) hm) hw
end RenewableSelfRevision.WitnessAudit
