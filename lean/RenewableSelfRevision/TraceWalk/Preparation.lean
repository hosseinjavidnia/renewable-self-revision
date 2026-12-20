import RenewableSelfRevision.TraceWalk.Midpoint
import Mathlib.Probability.ConditionalProbability

/-! Lebesgue preparation and positivity of survival from points with room. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v m : ι → ℝ) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ)
variable {T x G} {γ : ℝ} (hg : Joint.Geometry G γ)

include hg in
omit [DecidableEq κ] in
theorem reach_pos (hx : 0 ≤ x) (hi : Room G x) :
    0 < reach D G T x := by
  obtain ⟨d,hd,h⟩ := hi
  have hm : (0 : C(Time T,ι → ℝ)) ∈ strict G x T := by
    refine ⟨d,hd,hd,fun t => ?_⟩
    have hh : Wiener.reflectionAt x (0:C(Time T,ι → ℝ)) t = x := by
      funext i
      have hh := Wiener.prefix_bounded (0 : C(Time T,ι → ℝ)) t i
      have he := (reflected_no_spill_iff hh (x:=x i) (a:=0)).mpr
        (by rintro _ ⟨s,rfl⟩; simpa using (hx i : 0 ≤ x i))
      rw [add_zero] at he
      exact he
    simpa [hh] using h
  have hl : 0 < Wiener.window D T (strict G x T) := by
    have hc : Continuous (Wiener.restrictPath (E:=ι → ℝ) T) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      simp only [Wiener.restrictPath,ContinuousMap.coe_mk,Wiener.timePoint]
      fun_prop
    rw [Wiener.window,Measure.map_apply (Wiener.restrictPath_measurable _)
      (strict_open hg).measurableSet]
    exact (Measure.mem_support_iff_forall _).mp (Wiener.zero_supported D) _
      (((strict_open hg).preimage hc).mem_nhds hm)
  exact ENNReal.toReal_pos (ne_of_gt (hl.trans_le (measure_mono
    fun _ hw => inside_sub G x T hg.down hw))) (measure_ne_top _ _)

include hg in
theorem volume_pos : 0 < volume G := by
  let U := {u : ι → ℝ | ∀ i, 0 < u i ∧ u i < γ}
  have hu : IsOpen U := by
    unfold U
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const
      (continuous_apply i)).inter (isOpen_lt (continuous_apply i) continuous_const)
  have he : U.Nonempty := ⟨fun _ => γ/2,fun _ => ⟨half_pos hg.pos,half_lt_self hg.pos⟩⟩
  exact (hu.measure_pos volume he).trans_le (measure_mono fun u h =>
    hg.down _ hg.box _ (fun i => (h i).1.le) (fun i => (h i).2.le))

def uniform (G : Set (ι → ℝ)) := ProbabilityTheory.cond volume G
def start (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (G : Set (ι → ℝ)) (T : ℝ) :=
  (uniform G).prod (Wiener.window D T)

include hg in
theorem uniform_prob : IsProbabilityMeasure (uniform G) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (volume_pos hg).ne'
    hg.compact.measure_lt_top.ne

def pass (G : Set (ι → ℝ)) (T : ℝ) :=
  {p : (ι → ℝ) × C(Time T,ι → ℝ) | p.2 ∈ Wiener.reflectedEvent T G p.1}

def seen (t : Time T) (i : ι) (ε : ℝ) :=
  {p : (ι → ℝ) × C(Time T,ι → ℝ) | Wiener.reflectionAt p.1 p.2 t i < ε}

theorem continuous_pair (t : Time T) :
    Continuous (fun p : (ι → ℝ) × C(Time T,ι → ℝ) => Wiener.reflectionAt p.1 p.2 t) := by
  refine continuous_pi fun i => LipschitzWith.continuous (K:=3) ?_
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Prod.dist_eq,Real.dist_eq]
  have hx : |p.1 i-q.1 i| ≤ dist p.1 q.1 := by rw [← Real.dist_eq]; exact dist_le_pi_dist .. 
  have hh (s : Set.Iic t) : |p.2 s.val i - q.2 s.val i| ≤ dist p.2 q.2 := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist ..).trans (ContinuousMap.dist_apply_le_dist _)
  have he := reflected_lipschitz _ _ (Wiener.prefix_bounded p.2 t i)
    (Wiener.prefix_bounded q.2 t i) hx hh ⟨t,Set.mem_Iic.mpr (le_refl t)⟩
  apply he.trans
  norm_num
  linarith only [le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

include hg in
theorem pass_measurable : MeasurableSet (pass G T) := by
  have hh : IsClosed (pass G T) := by
    change IsClosed {p : (ι → ℝ) × C(Time T,ι → ℝ) |
      ∀ t, Wiener.reflectionAt p.1 p.2 t ∈ G}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun t => hg.compact.isClosed.preimage (continuous_pair t)
  exact hh.measurableSet

theorem seen_measurable (t : Time T) (i : ι) (ε : ℝ) :
    MeasurableSet (seen t i ε) :=
  measurableSet_lt ((continuous_apply i).comp (continuous_pair t)).measurable measurable_const

include hg in
omit [DecidableEq κ] in
theorem reach_measurable : Measurable (reach D G T) :=
  (measurable_measure_prodMk_left (ν:=Wiener.window D T) (pass_measurable hg)).ennreal_toReal

include hg in
omit [DecidableEq κ] in
theorem reach_integral_pos : 0 < ∫ x in G, reach D G T x := by
  haveI : IsFiniteMeasure (volume.restrict G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hg.compact.measure_lt_top⟩
  have hi : IntegrableOn (reach D G T) G := by
    exact (integrable_const (1:ℝ)).mono' (reach_measurable D hg).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
  rw [integral_pos_iff_support_of_nonneg (f:=reach D G T) (fun _ => measureReal_nonneg) hi]
  have hs : Function.support (reach D G T) =ᵐ[volume.restrict G] Set.univ := by
    filter_upwards [room_ae hg] with x hx
    exact propext (iff_true_intro (reach_pos D hg hx.1 hx.2).ne')
  rw [measure_congr hs,Measure.restrict_apply_univ]
  exact volume_pos hg

end RenewableSelfRevision.TraceWalk
