import RenewableSelfRevision.Energy.Estimate
/-! Relative compactness under uniform one-sided translation control
and compact support. The control can hold just eventually at each scale. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {l : Filter I}
  {u : I → H} {M ε : ℝ}

theorem Weak.uniform_zero {K : Set H} (hw : Weak u l 0)
    (hb : ∀ᶠ i in l, ‖u i‖ ≤ M) (hc : IsCompact K) (hp : 0 < ε) :
    ∀ᶠ i in l, ∀ y ∈ K, |⟪u i,y⟫| ≤ ε := by
  let δ := ε / (2*(|M|+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,_,hs⟩ := hc.elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hd)
  have he : ∀ᶠ i in l, ∀ x ∈ s, |⟪u i,x⟫| < ε/2 := by
    refine (eventually_all_finite s.finite_toSet).mpr ?_
    intro x _
    exact (hw x).abs.eventually_lt_const (by simpa using half_pos hp)
  filter_upwards [hb,he] with i hi hi' y hy
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hs hy)
  have hyx : ‖y-x‖ < δ := by rwa [← dist_eq_norm]
  have h1 := (abs_real_inner_le_norm (u i) (y-x)).trans
    (mul_le_mul (hi.trans (le_abs_self M)) hyx.le (norm_nonneg _) (abs_nonneg M))
  have h2 : |M| * δ ≤ ε/2 := by
    have hh := (div_mul_cancel₀ ε (by positivity : 2*(|M|+1) ≠ 0))
    change δ * _ = _ at hh
    nlinarith
  rw [inner_sub_right] at h1
  have hh := abs_le.mp (h1.trans h2)
  have hx' := abs_lt.mp (hi' _ hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {ι : Type*} [Fintype ι] {D : Set (ι → ℝ)}
  {g : I → Space ι} {f : Space ι}

def cube (ι : Type*) (d : ℝ) := Icc (0:ι → ℝ) (fun _ => d)
theorem cube_compact (ι : Type*) [Fintype ι] (d : ℝ) : IsCompact (cube ι d) := isCompact_Icc
theorem cube_volume {d : ℝ} (hd : 0 < d) :
    0 < volume.real (cube ι d) := by
  rw [Measure.real,cube,Real.volume_Icc_pi,ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ => by simpa [hd.le] using hd

def Controlled (g : I → Space ι) (l : Filter I) :=
  ∀ ε > (0:ℝ), ∃ δ > 0, ∀ᶠ i in l, ∀ v ∈ cube ι δ, ‖ahead v (g i) - g i‖ ≤ ε

theorem compact_zero (hD : IsCompact D) (ho : D ⊆ quadrant ι)
    (hs : ∀ᶠ i in l, supported D (g i))
    (hw : Weak g l 0) (hb : ∀ᶠ i in l, ‖g i‖ ≤ M) (hc : Controlled g l) :
    Tendsto g l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have ht : Tendsto (fun η : ℝ => M*η) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (α:=ℝ)).mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_mul M
  obtain ⟨η,he,hη⟩ := ((ht.eventually_lt_const (sq_pos_of_pos hp)).and self_mem_nhdsWithin).exists
  obtain ⟨δ,hd,hδ⟩ := hc η hη
  let G := cube ι δ
  have hG := cube_compact ι δ
  have hmu : 0 < volume.real G := cube_volume hd
  have hr : Tendsto (fun r : ℝ => (M^2+volume.real D)*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (α:=ℝ)).mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_mul (M^2+volume.real D)
  obtain ⟨r,h1,h2⟩ := ((hr.eventually_lt_const
    (mul_pos hmu (sub_pos.mpr he))).and self_mem_nhdsWithin).exists
  have hk := hD.image ((move_cont (oneOn hG)).comp continuous_neg)
  filter_upwards [hs,hb,hδ,hw.uniform_zero hb hk h2] with i hsi hbi hdi hwi
  have hl := estimate hD hG hsi ho hbi hdi (le_of_lt h2)
    (fun x hx => hwi _ ⟨x,hx,rfl⟩)
  have hh := lt_of_mul_lt_mul_left (hl.trans_lt h1) hmu.le
  rw [dist_zero_right]
  nlinarith [norm_nonneg (g i)]

end RenewableSelfRevision.Energy
