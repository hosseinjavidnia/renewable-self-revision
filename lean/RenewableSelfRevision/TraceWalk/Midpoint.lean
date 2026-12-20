import RenewableSelfRevision.TraceWalk.Synchronized

/-! The exact density identity at every positive time and every positive
strip width. The starting distribution is Lebesgue measure on the joint
admissible set and its normalization cancels in conditional probabilities. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v m : ι → ℝ) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ)
variable {T x G} {γ : ℝ} (hv : ∀ i, 0 < v i) (ht : 0 < T)
  (hg : Joint.Geometry G γ) (hD : Diagonal v D) (i : ι) {ε : ℝ} (he : 0 < ε)

include hg in
theorem room_ae : ∀ᵐ x ∂volume.restrict G, 0 ≤ x ∧ Room G x := by
  have ha : ∀ᵐ x ∂volume.restrict G, x ∉ frontier G := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa using hg.convex.addHaar_frontier (volume : Measure (ι → ℝ))
  filter_upwards [ha,ae_restrict_mem hg.compact.isClosed.measurableSet] with x hf hx
  exact ⟨hg.nn _ hx,room_of_interior (by_contra fun h => hf ⟨subset_closure hx,h⟩)⟩

include hv ht hD hg

theorem reach_integral (J : Set (ι → ℝ)) :
    Tendsto (fun n => ∫ x in G ∩ J, mass v 0 G (mesh v T n) (n+1) x ^2)
      atTop (𝓝 (∫ x in G ∩ J, reach D G T x ^2)) := by
  haveI : IsFiniteMeasure (volume.restrict (G ∩ J)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono Set.inter_subset_left).trans_lt hg.compact.measure_lt_top⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    have hh := orbit_ae v hg (mesh_pos v hv ht n) (n+1)
    exact ((Lp.aestronglyMeasurable _).congr hh).restrict.pow _
  · exact integrable_const _
  · intro n
    refine ae_of_all _ fun x => ?_
    have hh' := probability_bounds (chain v hv) () (n+1) (accepted G (mesh v T n) x)
    rw [Real.norm_of_nonneg (sq_nonneg _),no_price _ _ _ hv]
    exact pow_le_one₀ hh'.1 hh'.2
  · have hh := ae_restrict_of_ae_restrict_of_subset (show G ∩ J ⊆ G from Set.inter_subset_left) (room_ae hg)
    filter_upwards [hh] with x hx
    exact (reach_limit D v hv ht hg hD hx.1 hx.2).pow 2

include he in
theorem glance_integral :
    Tendsto (fun n => ∫ x in G, via v G (mesh v T n) hv i ε (n+1) (n+1) x)
      atTop (𝓝 (∫ x in G, glance D G ht i ε x)) := by
  haveI : IsFiniteMeasure (volume.restrict G) := ⟨by rw [Measure.restrict_apply_univ]; exact hg.compact.measure_lt_top⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    have hh := via_ae v hg (mesh_pos v hv ht n) hv i ε (n+1) (n+1)
    exact ((Lp.aestronglyMeasurable _).congr hh).restrict
  · exact integrable_const _
  · intro n
    refine ae_of_all _ fun x => ?_
    have hh := via_bounds v G (mesh v T n) hv i ε (n+1) (n+1) x
    exact (Real.norm_of_nonneg hh.1).trans_le hh.2
  · filter_upwards [room_ae hg] with x hx
    exact glance_limit D v hv ht hg hD i he hx.1 hx.2

include he in
theorem midpoint :
    (∫ x in G, glance D G ht i ε x) = ∫ x in G ∩ band i ε, reach D G T x ^2 := by
  apply tendsto_nhds_unique (glance_integral D v hv ht hg hD i he)
  exact (reach_integral D v hv ht hg hD (band i ε)).congr fun n =>
    (reversible v hg (mesh_pos v hv ht n) hv i ε (n+1)).symm

include i in
theorem denominator :
    (∫ x in G, reach D G (T+T) x) = ∫ x in G, reach D G T x ^2 := by
  have hh := midpoint D v hv ht hg hD i (by norm_num : (0:ℝ) < 2)
  have he : G ∩ band i 2 = G :=
    Set.inter_eq_self_of_subset_left fun x hx => lt_of_le_of_lt (hg.cap x hx i) (by norm_num)
  simp_rw [glance,strip_whole (mid ht) i hg,he] at hh
  exact hh



end RenewableSelfRevision.TraceWalk
