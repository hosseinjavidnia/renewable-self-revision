import RenewableSelfRevision.Ground.Fubini
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace RenewableSelfRevision.Ground
open RenewableSelfRevision.Energy Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {G : Set (ι → ℝ)} {γ : ℝ}
  {f g : Trial G} {x y : Space ι} {d e : ι → Space ι}

theorem distance_test (G : Set (ι → ℝ)) :
    ∃ U : (ι → ℝ) → ℝ, LipschitzWith 1 U ∧ (∀ a, 0 ≤ U a) ∧
      (∀ a ∉ G, U a = 0) ∧ ∀ a ∈ interior G, 0 < U a := by
  by_cases hn : (Gᶜ).Nonempty
  · refine ⟨fun a => Metric.infDist a Gᶜ,Metric.lipschitz_infDist_pt _,
      fun _ => Metric.infDist_nonneg,fun _ ha => Metric.infDist_zero_of_mem ha,?_⟩
    intro a ha
    apply (Metric.infDist_pos_iff_notMem_closure hn).mp
    rw [closure_compl]
    exact not_not.mpr ha
  · refine ⟨fun _ => 1,?_,fun _ => zero_le_one,
      fun a ha => (hn ⟨a,ha⟩).elim,fun _ _ => zero_lt_one⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp

theorem positive_trial (hG : G ⊆ cube ι 1) (hi : (interior G).Nonempty) :
    ∃ (g : Trial G) (U : (ι → ℝ) → ℝ), ⇑g.amp =ᵐ[volume] U ∧
      Continuous U ∧ ∀ a ∈ interior G, 0 < U a := by
  obtain ⟨u,hl,hn,hz,hp⟩ := distance_test G
  have hs : Function.support u ⊆ cube ι 1 :=
    fun a ha => hG (by_contra fun ha' => ha (hz a ha'))
  have hm : MemLp u 2 volume := hl.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (cube_compact ι 1) hs)
  let x : Space ι := hm.toLp u
  have hx : ⇑x =ᵐ[volume] u := hm.coeFn_toLp
  have hx₀ : x ≠ 0 := by
    intro he
    rw [he] at hx
    have hu : u = 0 := Measure.eq_of_ae_eq (hx.symm.trans (Lp.coeFn_zero ℝ 2 volume))
      hl.continuous continuous_const
    obtain ⟨a,ha⟩ := hi
    exact (hp a ha).ne' (congrFun hu a)
  have hn' : 0 ≤ x := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hx] with a he
    rw [he]
    exact hn a
  have hg : supported G x := by
    filter_upwards [hx] with a he ha
    exact he.trans (hz a ha)
  have hh (a b) : |u a - u b| ≤ ‖a-b‖ := by
    simpa [Real.dist_eq,dist_eq_norm] using hl.dist_le_mul a b
  choose d hd using fun i => test_grad i hx
    (fun a ha => hz a (fun h => ha (hG h))) hh
  obtain ⟨g,he,_⟩ := normalize hg hn' hx₀ hd
  refine ⟨g,fun a => ‖x‖⁻¹*u a,?_,continuous_const.mul hl.continuous,
    fun a ha => mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx₀)) (hp a ha)⟩
  rw [he]
  filter_upwards [Lp.coeFn_smul ‖x‖⁻¹ x,hx] with a ha hu
  rw [ha,Pi.smul_apply,hu,smul_eq_mul]

theorem full_support (hv : ∀ i, 0 < v i) (hf : Lowest v f)
    (hc : Convex ℝ G) (hG : G ⊆ cube ι 1) (hb : cube ι γ ⊆ G) (hγ : 0 < γ) :
    ∀ᵐ a ∂volume, a ∈ interior G → f.amp a ≠ 0 := by
  have hi := (box_interior (fun _ : ι => hγ)).mono (interior_mono hb)
  obtain ⟨g,U,hg,hu,hp⟩ := positive_trial hG hi
  exact full_support_of_test hv hf hc (fun _ ha => (hG ha).1) hb hγ hg hu hp


theorem Optimal.full_support (hv : ∀ i, 0 < v i) (hf : Lowest v f)
    (hc : Convex ℝ G) (hG : G ⊆ cube ι 1) (hb : cube ι γ ⊆ G) (hγ : 0 < γ)
    (hx : Optimal v f x) (hn : 0 ≤ x) (hp : x ≠ 0) :
    ∀ᵐ a ∂volume, a ∈ interior G → x a ≠ 0 := by
  obtain ⟨g,hg,he⟩ := Optimal.normalize hf hx hn hp
  have hh := RenewableSelfRevision.Ground.full_support hv hg hc hG hb hγ
  rw [he] at hh
  filter_upwards [hh,Lp.coeFn_smul ‖x‖⁻¹ x] with a ha hd hi hz
  apply ha hi
  rw [hd,Pi.smul_apply,hz,smul_zero]

theorem Optimal.one_sign (hv : ∀ i, 0 < v i) (hf : Lowest v f)
    (hc : Convex ℝ G) (hG : G ⊆ cube ι 1) (hb : cube ι γ ⊆ G) (hγ : 0 < γ)
    (hx : Optimal v f x) : 0 ≤ x ∨ x ≤ 0 := by
  obtain ⟨ha,hs⟩ := Optimal.pair hv hf (Optimal.abs hv hf hx) hx
  by_cases hp : |x|-x = 0
  · exact Or.inl ((abs_nonneg x).trans_eq (sub_eq_zero.mp hp))
  by_cases hn : |x|+x = 0
  · exact Or.inr (by simpa only [zero_add] using
      (add_le_add_right (abs_nonneg x) x).trans_eq hn)
  have he := Optimal.full_support hv hf hc hG hb hγ ha
    (neg_le_iff_add_nonneg.mp (neg_le_abs x)) hn
  have he' := Optimal.full_support hv hf hc hG hb hγ hs
    (sub_nonneg.mpr (le_abs_self _)) hp
  obtain ⟨a,hi,_,hu,hv',h₁,h₂,h₃⟩ := test_point hc f
    (he.and (he'.and ((Lp.coeFn_add |x| x).and
      ((Lp.coeFn_sub |x| x).and (Lp.coeFn_abs x)))))
  change |x| a = |x a| at h₃
  rcases le_total 0 (x a) with h|h
  · exact ((hv' hi) (by rw [h₂,Pi.sub_apply,h₃,abs_of_nonneg h,sub_self])).elim
  · exact ((hu hi) (by rw [h₁,Pi.add_apply,h₃,abs_of_nonpos h,neg_add_cancel])).elim

theorem eq_of_order (f g : Trial G) (h : f.amp ≤ g.amp) : f.amp = g.amp := by
  have hh : ‖f.amp+f.amp‖ ≤ ‖f.amp+g.amp‖ :=
    norm_le_norm_of_abs_le_abs ((abs_of_nonneg (add_nonneg f.nn f.nn)).trans_le
      ((add_le_add_left h _).trans (le_abs_self _)))
  rw [← two_smul ℝ f.amp,norm_smul,Real.norm_eq_abs,f.unit] at hh
  norm_num at hh
  have he := par_norm f.amp g.amp
  rw [f.unit,g.unit] at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (f.amp-g.amp)]

theorem lowest_unique (hv : ∀ i, 0 < v i) (hf : Lowest v f) (hg : Lowest v g)
    (hc : Convex ℝ G) (hG : G ⊆ cube ι 1) (hb : cube ι γ ⊆ G) (hγ : 0 < γ) :
    f.amp = g.amp := by
  have he := (Optimal.pair hv hf (opt_of_min hf hf) (opt_of_min hf hg)).2
  rcases Optimal.one_sign hv hf hc hG hb hγ he with h|h
  · exact (eq_of_order g f (sub_nonneg.mp h)).symm
  · exact eq_of_order f g (sub_nonpos.mp h)

end RenewableSelfRevision.Ground

