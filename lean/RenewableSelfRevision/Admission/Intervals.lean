import RenewableSelfRevision.Admission.Forecast
noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning Set Real Filter Topology
open scoped Classical
variable (P : Plan)

variable {p b ξ : ℝ}

theorem belief_at (hp : p ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    ContinuousAt (belief P p) (reference b) := by
  have ha := rates_at b 0 (by decide)
  have hh := rates_at b 1 (by decide)
  unfold belief
  apply ContinuousAt.div
  · unfold calm
    fun_prop
  · unfold mix calm
    fun_prop
  · rw [(ref_special b).1,(ref_special b).2.1]
    exact (stay hp (clock P).1.le).1.ne'

theorem none_at (hp : p ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    ContinuousAt (noneLeft P p) (reference b) := by
  have ha := rates_at b 0 (by decide)
  have hh := rates_at b 1 (by decide)
  have hf := belief_at P hp b
  unfold noneLeft mix calm
  fun_prop

theorem estimate_at (x : Bits P.n) (hp : p ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    ContinuousAt (estimate P x p) (reference b) := by
  have ha := forecast_at P x (rates_at b 0 (by decide))
  have hh := forecast_at P x (rates_at b 1 (by decide))
  have h := belief_at P hp b
  have hn := none_at P hp b
  have hc : ContinuousAt (fun v : Param => v 4) (reference b) := (continuous_apply _).continuousAt
  exact (hc.mul (((continuousAt_const.sub h).mul ha).add (h.mul hh))).add
    ((continuousAt_const.sub hc).mul hn)

theorem compare_at (hp : p ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    ContinuousAt (compare P p) (reference b) := by
  have ha := late_at P (rates_at b 0 (by decide)) (epoch P)
  have hh := late_at P (rates_at b 1 (by decide)) (epoch P)
  have h := belief_at P hp b
  exact (none_at P hp b).max (((continuousAt_const.sub h).mul ha).add (h.mul hh))

theorem brackets {A D : Param → ℝ} {w : Param} (ha : ContinuousAt A w)
    (hd : ContinuousAt D w) (hg : D w < A w) (hx : 0 < ξ) :
    ∃ l u : ℚ, u < l ∧ ∀ᶠ v in 𝓝 w, D v < u ∧ l < A v ∧ A v - ξ < l := by
  obtain ⟨l,hl,hr⟩ := exists_rat_btwn (max_lt hg (show A w-ξ < A w by linarith))
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (lt_of_le_of_lt (le_max_left ..) hl)
  have he := lt_of_le_of_lt (le_max_right ..) hl
  refine ⟨l,u,by exact_mod_cast hu',?_⟩
  filter_upwards [hd.eventually (gt_mem_nhds hu),
    ha.eventually (lt_mem_nhds hr),
    ha.eventually (gt_mem_nhds (show A w < l+ξ by linarith))] with v h₁ h₂ h₃
  exact ⟨h₁,h₂,sub_lt_iff_lt_add.mpr h₃⟩

def proved (x : Bits P.n) (p ξ : ℝ) (s : Set Param) : Prop :=
  ∃ l u : ℚ, u < l ∧ ∀ v ∈ s,
    compare P p v < u ∧ l < estimate P x p v ∧ estimate P x p v - ξ < l

def safe (v : Param) : Prop := factor v < 101/1000 ∧ charge v < 201/1000

theorem box (hp : p ∈ Ioo (0:ℝ) 1) (hξ : 0 < ξ)
    (h : ∀ x, usual P x → direct p (epoch P) < actual P x p b) :
    ∃ r > (0:ℝ), (∀ x, usual P x → proved P x p ξ (Metric.ball (reference b) r))
      ∧ ∀ v ∈ Metric.ball (reference b) r, safe v := by
  let G := {x : Bits P.n // usual P x}
  have hw (x : G) : compare P p (reference b) < estimate P x.1 p (reference b) := by
    rw [(fixed_rule P x.1 p b).1,(fixed_rule P x.1 p b).2]
    exact h x.1 x.2
  choose l u hu ht using fun x : G =>
    brackets (estimate_at P x.1 hp b) (compare_at P hp b) (hw x) hξ
  have hc : ∀ᶠ v in 𝓝 (reference b), safe v := by
    obtain ⟨hf,hg⟩ := physical_at b
    exact (hf.eventually (gt_mem_nhds (show factor (reference b) < 101/1000 by
      rw [(ref_special b).2.2.1];norm_num))).and
      (hg.eventually (gt_mem_nhds (show charge (reference b) < 201/1000 by
        rw [(ref_special b).2.2.2];norm_num)))
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp ((eventually_all.mpr ht).and hc)
  exact ⟨r,hr,fun x hx => ⟨l ⟨x,hx⟩,u ⟨x,hx⟩,hu ⟨x,hx⟩,
    fun _ hv => (hh hv).1 ⟨x,hx⟩⟩,fun _ hv => (hh hv).2⟩

end RenewableSelfRevision.Admission
