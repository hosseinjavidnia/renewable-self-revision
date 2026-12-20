import RenewableSelfRevision.Probe.Profile

/-! A finite protocol is assessed at its actual starting state. We need
a dilational sandwich at every such state, even states reached after long
histories. No independence of successive queries is required. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Real Upper
open scoped Classical
variable {ι S : Type*} {r : (ι → ℝ) → ℝ} {θ e b : ℝ} {f : ℝ → (ι → ℝ) → S → ℝ}

def squeeze (D : Set (ι → ℝ)) (test : ℝ → (ι → ℝ) → S → Prop) (B e : ℝ) :=
  ∀ x ∈ box ι, ∀ i, (x ∈ dilate (1-e) D → test B x i) ∧
    (test B x i → x ∈ dilate (1+e) D)

def brackets (D : Set (ι → ℝ)) (test : ℝ → (ι → ℝ) → S → Prop) :=
  ∀ e ∈ Ioo (0:ℝ) 1, ∀ᶠ B in atTop, squeeze D test B e

def check (f : ℝ → (ι → ℝ) → S → ℝ) (θ : ℝ) (B : ℝ) (x : ι → ℝ) (i : S) :=
  θ ≤ f B x i

namespace Profile
variable (h : Profile r θ)
include h

theorem inner (hu : uniform r f) (he : e ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ B in atTop, ∀ x ∈ box ι, ∀ i, x ∈ dilate (1-e) (region r θ) → check f θ B x i := by
  have hb : 1-e ∈ Ico (0:ℝ) 1 := ⟨(sub_pos.mpr he.2).le,sub_lt_self _ he.1⟩
  have hg := h.gap hb
  filter_upwards [hu _ (sub_pos.mpr hg)] with B hB
  intro x hx i h'
  rw [dilate_image (sub_pos.mpr he.2)] at h'
  obtain ⟨y,hy,rfl⟩ := h'
  have hl := (h.contract hy.1 h.demand hy.2 hb).2
  have hw := (abs_lt.mp (hB i _ hx)).1
  unfold check
  linarith

theorem outer (hu : uniform r f) (he : 0 < e) :
    ∀ᶠ B in atTop, ∀ x ∈ box ι, ∀ i, check f θ B x i → x ∈ dilate (1+e) (region r θ) := by
  let b := (1+e)⁻¹
  have hb : b ∈ Ico (0:ℝ) 1 :=
    ⟨inv_nonneg.mpr (by linarith),inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hc : ContinuousAt (fun c => exp (b*log c + (1-b)*log (r 0))) θ :=
    Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul (continuousAt_log h.demand.ne')).add continuousAt_const)
  obtain ⟨c,hc1,hc2⟩ := ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
    (h.gap hb) |>.and (Ioo_mem_nhdsLT h.demand)).exists
  have hcp : 0 < c := hc2.1
  filter_upwards [hu _ (sub_pos.mpr hc2.2)] with B hB
  intro x hx i h'
  have hw := (abs_lt.mp (hB i _ hx)).2
  unfold check at h'
  have hl := h.contract hx hcp (by linarith) hb
  exact ⟨hl.1,hc1.le.trans hl.2⟩

theorem bracket (hu : uniform r f) : brackets (region r θ) (check f θ) := by
  intro e he
  filter_upwards [h.inner hu he,h.outer hu he.1] with B h1 h2 x hx i
  exact ⟨h1 x hx i,h2 x hx i⟩
end Profile

theorem vanishing {F : ℝ → ℝ → Prop}
    (h : ∀ e ∈ Ioo (0:ℝ) 1, ∀ᶠ B in atTop, F B e) :
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ᶠ B in atTop, d B ∈ Ioo (0:ℝ) 1 ∧ F B (d B) := by
  let G (B : ℝ) := {e | e ∈ Ioo (0:ℝ) 1 ∧ F B e}
  have hb (B : ℝ) : BddBelow (G B) := ⟨0,fun _ he => he.1.1.le⟩
  have ha (B : ℝ) : ∃ t, (0 < B ∧ (G B).Nonempty) →
      t ∈ G B ∧ t < sInf (G B) + B⁻¹ := by
    by_cases q : 0 < B ∧ (G B).Nonempty
    · obtain ⟨t,ht⟩ := exists_lt_of_csInf_lt q.2
        (lt_add_of_pos_right _ (inv_pos.mpr q.1))
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun he => (q he).elim⟩
  choose d hd using ha
  have he : ∀ᶠ B in atTop, d B ∈ G B ∧ d B < sInf (G B) + B⁻¹ := by
    have hh : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    filter_upwards [h _ hh,eventually_gt_atTop 0] with B hB h0
    exact hd B ⟨h0,_,hh,hB⟩
  refine ⟨d,tendsto_order.mpr ⟨?_,?_⟩,he.mono fun _ h' => h'.1⟩
  · intro a ha'
    exact he.mono fun _ h' => ha'.trans h'.1.1.1
  · intro a ha'
    obtain ⟨c,hc,hc'⟩ := exists_between (lt_min ha' zero_lt_one)
    have hca := hc'.trans_le (min_le_left _ _)
    have hcr : c ∈ Ioo (0:ℝ) 1 := ⟨hc,hc'.trans_le (min_le_right _ _)⟩
    filter_upwards [he,h _ hcr,tendsto_inv_atTop_zero.eventually_lt_const
      (sub_pos.mpr hca)] with B hB hC hD
    have hi := csInf_le (hb B) (show c ∈ G B from ⟨hcr,hC⟩)
    exact hB.2.trans_le (by linarith)
end RenewableSelfRevision.Probe
