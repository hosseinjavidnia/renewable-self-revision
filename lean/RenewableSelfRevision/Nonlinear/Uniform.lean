import RenewableSelfRevision.Nonlinear.Continuity

/-! Joint continuity in the dilation and the price. All compact price
sets are allowed, including continuously parameterized families. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real Filter Topology
open scoped NNReal Classical
variable {κ ι E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {Z : Type*} [TopologicalSpace Z]
  (hs : Function.Surjective D) (hg : Domain G)
include hs hg

theorem loss_continuousAt {F : Z → (κ → ℝ) → (κ → ℝ)} {z : Z}
    (hf : Continuous (fun p : Z × (κ → ℝ) => F p.1 p.2))
    (hl : ∀ᶠ u in 𝓝 z, ∃ K : ℝ≥0, LipschitzWith K (F u) ∧ Ordered (F u)) :
    ContinuousAt (fun u => loss D (F u) G) z := by
  obtain ⟨K,hb,ho⟩ := hl.self_of_nhds
  obtain ⟨M,hm⟩ := hg.compact.exists_bound_of_continuousOn hb.continuous.continuousOn
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨d,hd,h⟩ := loss_uniform D hs hg M ε hε
  have he : ∀ᶠ u in 𝓝 z, ∀ x ∈ G, dist (F z x) (F u x) < d := by
    refine hg.compact.eventually_forall_of_forall_eventually ?_
    intro x _
    exact ((hb.continuous.comp continuous_snd).dist hf).continuousAt.eventually_lt
      continuousAt_const (by simpa using hd)
  filter_upwards [hl,he] with u hu heu
  obtain ⟨H,hc,ho'⟩ := hu
  exact h hb ho hc ho' hm fun x hx => (heu x hx).le

theorem loss_joint (hb : LipschitzWith K b) (ho : Ordered b) {a : ℝ} (ha : 0 < a) (m : κ → ℝ) :
    ContinuousAt (fun p : ℝ × (κ → ℝ) => loss D (plus b p.2) (Upper.dilate p.1 G)) (a,m) := by
  have hpos : ∀ᶠ p : ℝ × (κ → ℝ) in 𝓝 (a,m), 0 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt ha
  have hl : ContinuousAt (fun p : ℝ × (κ → ℝ) => loss D (scaled p.1 (plus b p.2)) G) (a,m) := by
    refine loss_continuousAt D hs hg (F := fun p : ℝ × (κ → ℝ) => scaled p.1 (plus b p.2)) ?_ ?_
    · have hbc := hb.continuous
      unfold scaled plus
      fun_prop
    · filter_upwards [hpos] with p hp
      exact ⟨_,scaled_lip _ (plus_lipschitz hb _),
        scaled_ordered hp (plus_lipschitz hb _) (ordered_plus hb ho _)⟩
  refine (hl.div (continuous_fst.pow 2).continuousAt (pow_ne_zero 2 ha.ne')).congr ?_
  filter_upwards [hpos] with p hp
  exact (loss_scale _ hp hs (plus_lipschitz hb _) (ordered_plus hb ho _) hg).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ))

omit hs hg [Fintype ι] in
theorem continuous_drift : Continuous (drift L) := by
  unfold drift
  fun_prop

omit hs hg in
theorem continuous_energy : Continuous (fun g : E →L[ℝ] ℝ => (energy L g:ℝ)) := by
  simp_rw [energy_real]
  fun_prop

omit hs
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (hr : Function.Surjective (X.comp L)) (hb : LipschitzWith K b) (ho : Ordered b)
include hr hb ho

theorem pressure_joint {a : ℝ} (ha : 0 < a) (g : E →L[ℝ] ℝ) :
    ContinuousAt (fun p : ℝ × (E →L[ℝ] ℝ) => pressure L X b (Upper.dilate p.1 G) p.2)
      (a,g) := by
  have h := (loss_joint _ hr hg hb ho ha (X (drift L g))).comp (x := (a,g))
    (f := fun p : ℝ × (E →L[ℝ] ℝ) => (p.1,X (drift L p.2)))
    (continuous_fst.prodMk (X.continuous.comp ((continuous_drift L).comp continuous_snd))).continuousAt
  refine (((continuous_energy L).comp continuous_snd).continuousAt.div_const 2 |>.sub h).congr ?_
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt
    (show (0:ℝ) < (a,g).1 from ha)] with p hp
  exact (pressure_identity L X hr hb ho (hg.dilate hp) _).symm

theorem pressure_continuous : Continuous (pressure L X b G) := by
  rw [continuous_iff_continuousAt]
  intro g
  have h := (pressure_joint hg L X hr hb ho one_pos g).comp (x:=g)
    (f := fun p => ((1:ℝ),p)) (continuous_const.prodMk continuous_id).continuousAt
  simpa [Function.comp_def,Upper.dilate] using h

theorem pressure_uniform {s : Set Z} (hk : IsCompact s) {g : Z → E →L[ℝ] ℝ} (hc : Continuous g) :
    TendstoUniformlyOn (fun a z => pressure L X b (Upper.dilate a G) (g z))
      (fun z => pressure L X b G (g z)) (𝓝 1) s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine hk.eventually_forall_of_forall_eventually ?_
  intro z _
  have h := (pressure_joint hg L X hr hb ho one_pos (g z)).comp (x:=((1:ℝ),z))
    (f := fun p : ℝ × Z => (p.1,g p.2))
    (continuous_fst.prodMk (hc.comp continuous_snd)).continuousAt
  refine (((pressure_continuous hg L X hr hb ho).comp
    (hc.comp continuous_snd)).continuousAt.dist h).eventually_lt continuousAt_const ?_
  simpa [Function.comp_def,Upper.dilate] using hε

end RenewableSelfRevision.Nonlinear
