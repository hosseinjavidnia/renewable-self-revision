import RenewableSelfRevision.Probe.Scalar

noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Upper Markov Markov.Law
open Joint Reserve
open scoped Classical
variable {S A : Type*} [Fintype A] [Fintype S] (Q : Law S A) (o : S)
  (L : S → A → List ℝ) {v T θ a : ℝ} {u : ℝ → ℝ} {f : ℝ → ℝ → S → ℝ}

theorem interval_geometry (ha : a ∈ Ioc (0:ℝ) 1) :
    Geometry (RobinPass.interval a) a := by
  have hp := ha.1
  refine ⟨?_,dilate_down hp box_down,RobinPass.interval_start hp,?_,
    dilate_nonneg hp box_geometry.nn,hp,?_⟩
  · rw [RobinPass.interval,dilate_image hp]
    exact box_geometry.convex.smul a
  · intro x hx j
    exact ((interval_iff hp x).mp hx).2.trans ha.2
  · rw [RobinPass.interval,dilate_image hp]
    exact box_geometry.compact.image (continuous_const.smul continuous_id)

/-- Required stock is defined by the best passing fill at that operating
mode. Existence of an endpoint maximiser is unnecessary. -/
def stockFloor (f : ℝ → ℝ → S → ℝ) (θ B : ℝ) (i : S) :=
  1 - sSup {x ∈ Icc (0:ℝ) 1 | θ ≤ f B x i}

omit [Fintype S] in
theorem floor_limit (ha : a ∈ Ioc (0:ℝ) 1)
    (h : brackets (RobinPass.interval a) (passes f θ)) (j : ℝ → S) :
    Tendsto (fun B => stockFloor f θ B (j B)) atTop (𝓝 (1-a)) := by
  obtain ⟨d,hd,hd'⟩ := vanishing h
  have hs : ∀ᶠ B in atTop, stockFloor f θ B (j B) ∈ Icc (1-(1+d B)*a) (1-(1-d B)*a) := by
    filter_upwards [hd'] with B hB
    have hc := sub_pos.mpr hB.1.2
    have hw := mul_pos hc ha.1
    let l := (1-d B)*a
    let U := {x ∈ Icc (0:ℝ) 1 | θ ≤ f B x (j B)}
    have hl : l ∈ Icc (0:ℝ) 1 :=
      ⟨hw.le,mul_le_one₀ (sub_le_self 1 hB.1.1.le) ha.1.le ha.2⟩
    have hm : l ∈ U := by
      refine ⟨hl,(hB.2 (fun _ => l) ⟨fun _ => hl.1,fun _ => hl.2⟩ (j B)).1 ?_⟩
      rw [twice,interval_iff hw]
      exact ⟨hl.1,le_rfl⟩
    have hu : ∀ x ∈ U, x ≤ (1+d B)*a := by
      intro x hx
      have hh := (hB.2 (fun _ => x) ⟨fun _ => hx.1.1,fun _ => hx.1.2⟩ (j B)).2 hx.2
      rw [twice,interval_iff (mul_pos (add_pos zero_lt_one hB.1.1) ha.1)] at hh
      exact hh.2
    exact ⟨sub_le_sub_left (csSup_le ⟨_,hm⟩ hu) 1,
      sub_le_sub_left (le_csSup ⟨_,hu⟩ hm) 1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=fun B => stockFloor f θ B (j B))
    (g:=fun B => 1-(1+d B)*a) (h:=fun B => 1-(1-d B)*a) ?_ ?_
    (hs.mono fun _ h' => h'.1) (hs.mono fun _ h' => h'.2)
  · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (((tendsto_const_nhds (x:=(1:ℝ))).add hd).mul_const a)
  · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (((tendsto_const_nhds (x:=(1:ℝ))).sub hd).mul_const a)

theorem surplus (hm : Duration.mean Q o L < 0) (ht : 0 < T) (hθ : θ < 1) :
    brackets (RobinPass.interval 1) (passes (scalar Q L T) θ) := by
  intro e he
  filter_upwards [Duration.negative_diffusive Q o L hm ht e he.1 θ hθ] with B hB x hx i
  rw [twice,twice,mul_one,mul_one,interval_iff (sub_pos.mpr he.2),
    interval_iff (add_pos zero_lt_one he.1)]
  exact ⟨fun h => (hB _ h i).le,
    fun _ => ⟨hx.1 (),(hx.2 ()).trans (le_add_of_nonneg_right he.1.le)⟩⟩

def nonePass (f : ℝ → ℝ → S → ℝ) (θ : ℝ) :=
  ∀ᶠ B in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ i, f B x i < θ

theorem overuse (hm : 0 < Duration.mean Q o L) (ht : 0 < T) (hθ : 0 < θ) :
    nonePass (scalar Q L T) θ := Duration.positive_diffusive Q o L hm ht θ hθ

theorem above (hm : Duration.mean Q o L = 0)
    (hv : 0 < Duration.variance Q o L) (ht : 0 < T)
    (hθ : Heat.u (Duration.variance Q o L) T 0 < θ) :
    nonePass (scalar Q L T) θ := by
  filter_upwards [scalar_limit Q o L hm hv ht _ (sub_pos.mpr hθ)] with B hB x hx i
  linarith [(abs_lt.mp (hB x hx i)).2,(Heat.u_strictAnti hv ht).antitoneOn
    (left_mem_Icc.mpr zero_le_one) hx hx.1]

def vanishes (f : ℝ → ℝ → S → ℝ) (θ : ℝ) :=
  ∀ a ∈ Ioc (0:ℝ) 1, ∀ᶠ B in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ i, θ ≤ f B x i → x ≤ a

theorem at_ceiling (hm : Duration.mean Q o L = 0)
    (hv : 0 < Duration.variance Q o L) (ht : 0 < T)
    (hθ : Heat.u (Duration.variance Q o L) T 0 ≤ θ) :
    vanishes (scalar Q L T) θ := by
  intro a ha
  have hh := Heat.u_strictAnti hv ht (left_mem_Icc.mpr zero_le_one)
    (Ioc_subset_Icc_self ha) ha.1
  filter_upwards [scalar_limit Q o L hm hv ht _ (sub_pos.mpr hh)] with B hB x hx i hi
  by_contra! h
  linarith [(abs_lt.mp (hB x hx i)).2,Heat.u_strictAnti hv ht (Ioc_subset_Icc_self ha) hx h]

end RenewableSelfRevision.Probe
