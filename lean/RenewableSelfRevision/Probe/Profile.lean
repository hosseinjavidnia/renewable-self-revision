import RenewableSelfRevision.Probe.Section
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Real
open scoped Classical
variable {ι J E : Type*} [Fintype ι] {r : (ι → ℝ) → ℝ} {θ b c : ℝ} {x : ι → ℝ}

structure Profile (r : (ι → ℝ) → ℝ) (θ : ℝ) : Prop where
  continuous : ContinuousOn r (box ι)
  decreasing : Antitone r
  inside : ∀ x ∈ box ι, 0 < r x → x ∈ interiorStarts ι
  positive : ∀ x ∈ interiorStarts ι, 0 < r x
  logconc : ConcaveOn ℝ (interiorStarts ι) fun x => log (r x)
  demand : 0 < θ
  slack : θ < r 0

def region (r : (ι → ℝ) → ℝ) (θ : ℝ) := {x | x ∈ box ι ∧ θ ≤ r x}

theorem profile [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] [DecidableEq J] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (ℓ : ι → E →L[ℝ] ℝ) (D : (J → ℝ) →L[ℝ] E)
    {T : ℝ} (hv : fluctuates ℓ D) (ht : 0 < T)
    (hθ : 0 < θ) (hs : θ < response ℓ D T 0) :
    Profile (response ℓ D T) θ := by
  refine ⟨response_continuous ℓ D hv ht,anti ℓ D T,?_,?_,concave ℓ D ht.le,hθ,hs⟩
  · intro y hy hy' j
    refine ⟨hy.1 j, (hy.2 j).lt_of_ne ?_⟩
    intro h
    exact hy'.ne' (wall ℓ D hv ht j h)
  · exact fun y hy => mass_pos ℓ D ht.le (fun j => (hy j).1) (fun j => (hy j).2)

namespace Profile
omit [Fintype ι]
variable (h : Profile r θ)
include h

theorem convex : Convex ℝ (region r θ) := by
  intro x hx y hy a b ha hb he
  have hx' := h.inside x hx.1 (h.demand.trans_le hx.2)
  have hy' := h.inside y hy.1 (h.demand.trans_le hy.2)
  refine ⟨box_geometry.convex hx.1 hy.1 ha hb he,
    (log_le_log_iff h.demand (h.positive _ (convex_starts hx' hy' ha hb he))).mp ?_⟩
  refine le_trans ?_ (h.logconc.2 hx' hy' ha hb he)
  simp only [smul_eq_mul]
  calc
    log θ = a * log θ + b * log θ := by rw [← add_mul,he,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (log_le_log h.demand hx.2) ha)
      (mul_le_mul_of_nonneg_left (log_le_log h.demand hy.2) hb)

theorem compact : IsCompact (region r θ) :=
  box_geometry.compact.of_isClosed_subset
    (box_geometry.compact.isClosed.isClosed_le continuousOn_const h.continuous)
    fun _ hx => hx.1

theorem down : Downward (region r θ) :=
  fun _ hx _ hy hle => ⟨box_down _ hx.1 _ hy hle,hx.2.trans (h.decreasing hle)⟩

theorem cube : ∀ᶠ b in 𝓝[>] (0:ℝ), (fun _ => b) ∈ region r θ := by
  let v : ℝ → ι → ℝ := fun t _ => t
  have hz : (0:ι → ℝ) ∈ box ι := ⟨le_rfl,fun _ => zero_le_one⟩
  have hv : Tendsto v (𝓝[>] 0) (𝓝[box ι] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_pi (fun _ => continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with t ht ht'
    exact ⟨fun _ => le_of_lt ht,fun _ => ht'.2.le⟩
  filter_upwards [((h.continuous _ hz).tendsto.comp hv).eventually_const_lt h.slack,
    hv.eventually self_mem_nhdsWithin] with b hb hb'
  exact ⟨hb',hb.le⟩

theorem geometry : ∃ γ, Joint.Geometry (region r θ) γ := by
  obtain ⟨γ,hg,hg'⟩ := (h.cube.and self_mem_nhdsWithin).exists
  exact ⟨γ,h.convex,h.down,hg,fun _ hx => hx.1.2,fun _ hx => hx.1.1,hg',h.compact⟩

/-- Uniform *strict* slack after contracting any level that lies below
the full-stock ceiling. No positive lower bound on any covariance eigenvalue
enters the argument. -/
theorem contract (hx : x ∈ box ι) (hc : 0 < c) (hle : c ≤ r x)
    (hb : b ∈ Ico (0:ℝ) 1) :
    b • x ∈ box ι ∧
    exp (b*log c + (1-b)*log (r 0)) ≤ r (b • x) := by
  have h0 : (0:ι → ℝ) ∈ interiorStarts ι := fun _ => ⟨le_rfl,zero_lt_one⟩
  have h1 := h.inside x hx (hc.trans_le hle)
  have hd := sub_nonneg.mpr hb.2.le
  have he : b + (1-b) = 1 := by ring
  have hz := convex_starts h1 h0 hb.1 hd he
  have hp := h.logconc.2 h1 h0 hb.1 hd he
  simp only [smul_zero,add_zero,smul_eq_mul] at hp hz
  refine ⟨⟨fun j => (hz j).1,fun j => (hz j).2.le⟩,?_⟩
  rw [← exp_log (h.positive _ hz),exp_le_exp]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left
    (log_le_log hc hle) hb.1) _).trans hp

theorem gap (hb : b ∈ Ico (0:ℝ) 1) : θ < exp (b*log θ + (1-b)*log (r 0)) := by
  rw [← log_lt_log_iff h.demand (exp_pos _),log_exp]
  nlinarith [mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr (log_lt_log h.demand h.slack))]
end Profile
end RenewableSelfRevision.Probe
