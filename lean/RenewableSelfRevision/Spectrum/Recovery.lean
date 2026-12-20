import RenewableSelfRevision.Spectrum.Scale

/-! No changes to the starting distribution as the horizon grows.
The contracted region is used for one lower bound, then removed. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι S A E : Type*} [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t a : ℝ} (h : Trace.Independent Q o Y ℓ) (hg : Joint.Geometry G γ)

local notation "v" => Trace.variance Q o Y ℓ
local notation "D" => res Q o Y ℓ

include h hg

theorem prepared (ha : 0 < a) (ha' : a < 1) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
    ∃ f : Energy.Space ι, ⇑f =ᵐ[volume] shape D v m G t ∧ 0 < ‖f‖ ∧
    ∃ u : Trial G, u.amp = unitize f ∧ bill v m u ≤
      C/t - Real.log (tilted D v m (Upper.dilate a G) t 0)/t := by
  obtain ⟨c,hc,hl⟩ := shape_lower D m hg ha ha' v
  let g := ground v m hg.compact
  have h0 : 0 < ‖g‖ := norm_ground m hg.pos (box hg) v hg.compact
  refine ⟨Real.log ‖g‖ - Real.log c,?_⟩
  intro t ht
  obtain ⟨f,hf,hs⟩ := shape_limit D m h.1 (resource_diagonal Q o Y ℓ h) hg ht.le
  have ht' := tilted_pos Q o Y ℓ m h (contracted hg ha ha') ht.le
  have he := hl t f hf
  have hp := (mul_pos ht' hc).trans_le he
  obtain ⟨u,hu,hb⟩ := shape_trial m h.1 hg ht hp hs
  refine ⟨f,hf,hp,u,hu,hb.trans ?_⟩
  rw [← sub_div,Real.log_div hp.ne' h0.ne']
  have hh := Real.log_le_log (mul_pos ht' hc) he
  rw [Real.log_mul ht'.ne' hc.ne'] at hh
  exact div_le_div_of_nonneg_right (by dsimp [g]; linarith) ht.le

theorem contracted_bound (ha : 0 < a) (ha' : a < 1) {r : ℝ}
    (hr : ∀ f : Trial G, r ≤ bill v m f) :
    r ≤ action Q o Y ℓ (Upper.dilate a G) m := by
  obtain ⟨C,hC⟩ := prepared Q o Y ℓ m h hg ha ha'
  have he := (tendsto_id.const_div_atTop C).sub
    (tilted_limit Q o Y ℓ m h (contracted hg ha ha'))
  rw [zero_sub,neg_add,neg_neg,← sub_eq_add_neg] at he
  apply ge_of_tendsto he
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  obtain ⟨_,_,_,u,_,hb⟩ := hC t ht
  exact (hr u).trans hb

theorem bill_glb : IsGLB (range (bill v m : Trial G → ℝ)) (action Q o Y ℓ G m) := by
  constructor
  · rintro _ ⟨f,rfl⟩
    exact lower_bill Q o Y ℓ m h hg f
  intro r hr
  let b := action Q o Y ℓ G (2 • m)
  let c := action Q o Y ℓ G m
  have h1 : Tendsto (fun a : ℝ => (2-a⁻¹)*r + (a⁻¹-1)*b) (𝓝[<] 1) (𝓝 r) := by
    have hl : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    have hh := hl.inv₀ one_ne_zero
    simpa [show (2:ℝ)-1=1 by norm_num] using (((tendsto_const_nhds (x:=(2:ℝ))).sub hh).mul_const r).add
      ((hh.sub_const 1).mul_const b)
  have h2 : Tendsto (fun a : ℝ => c/a^2) (𝓝[<] 1) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x:=c)).div
      ((show Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) from nhdsWithin_le_nhds).pow 2) (by norm_num)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1:ℝ)/2 < 1)] with a ha
  have ha0 : 0 < a := by linarith [ha.1]
  have h2a : 0 ≤ 2-a⁻¹ := by
    rw [sub_nonneg,← one_div,div_le_iff₀ ha0]; linarith [ha.1]
  have h1a : 0 ≤ a⁻¹-1 := by
    rw [sub_nonneg,← one_div,le_div_iff₀ ha0]; linarith [ha.2]
  change _ ≤ action Q o Y ℓ G m / a^2
  rw [← action_scale Q o Y ℓ m h hg ha0 ha.2]
  apply contracted_bound Q o Y ℓ _ h hg ha0 ha.2
  intro f
  have hh := add_le_add (mul_le_mul_of_nonneg_left (hr (mem_range_self f)) h2a)
    (mul_le_mul_of_nonneg_left (lower_bill Q o Y ℓ (2 • m) h hg f) h1a)
  apply hh.trans_eq
  have ht (a : ℝ) : bill v (a • m) f = cost v f + a*((∑ i, m i*surface f i)/2) := by
    simp only [bill,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_div_assoc]
  rw [show (2 • m) = (2:ℝ) • m by simp [two_smul],ht,ht,bill]
  ring

end RenewableSelfRevision.Spectrum
