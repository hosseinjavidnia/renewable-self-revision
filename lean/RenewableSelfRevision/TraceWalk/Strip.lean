import RenewableSelfRevision.TraceWalk.Atom

/-! Face strip observations, including the moving upper and lower tests
for a discrete observation with a vanishing interpolation error. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v m : ι → ℝ) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ)
variable {T x G} (t : Time T) (i : ι) {ε : ℝ} (he : 0 < ε) (ht : 0 < t.val)
  {γ : ℝ} (hg : Joint.Geometry G γ)

def strip (G : Set (ι → ℝ)) (x : ι → ℝ) (t : Time T) (i : ι) (ε : ℝ) :=
  Wiener.reflectedEvent T G x ∩
    {w : C(Time T,ι → ℝ) | Wiener.reflectionAt x w t i < ε}

def innerStrip (G : Set (ι → ℝ)) (x : ι → ℝ) (t : Time T) (i : ι) (ε : ℝ) :=
  inside G x T ∩
    {p : ℝ × C(Time T,ι → ℝ) | Wiener.reflectionAt x p.2 t i + p.1 < ε}

def outerStrip (G : Set (ι → ℝ)) (x : ι → ℝ) (t : Time T) (i : ι) (ε : ℝ) :=
  outside G x T ∩
    {p : ℝ × C(Time T,ι → ℝ) | Wiener.reflectionAt x p.2 t i ≤ ε + p.1}

theorem outerStrip_closed : IsClosed (outerStrip G x t i ε) :=
  (outside_closed ..).inter (isClosed_le
    ((Wiener.reflection_lipschitz x t i).continuous.comp continuous_snd)
    (continuous_const.add continuous_fst))

include hg in
theorem innerStrip_open : IsOpen (innerStrip G x t i ε) :=
  (inside_open G x T hg.down).inter (isOpen_lt
    (((Wiener.reflection_lipschitz x t i).continuous.comp continuous_snd).add continuous_fst)
    continuous_const)

include hg in
theorem strip_measurable : MeasurableSet (strip G x t i ε) :=
  (Wiener.reflected_closed _ hg.compact.isClosed _).measurableSet.inter
    (measurableSet_lt (Wiener.reflection_lipschitz x t i).continuous.measurable measurable_const)

include he ht hg in
theorem strip_ae (hD : Diagonal v D) (hv : ∀ i, 0 < v i) (hx : 0 ≤ x) (hi : Room G x) :
    ∀ᵐ w ∂Wiener.window D T,
      ((0,w) ∈ innerStrip G x t i ε ↔ w ∈ strip G x t i ε) ∧
      ((0,w) ∈ outerStrip G x t i ε ↔ w ∈ strip G x t i ε) := by
  have hn : ∀ᵐ w ∂Wiener.window D T, Wiener.reflectionAt x w t i ≠ ε := by
    rw [ae_iff]
    simpa [level] using level_null D v t i he ht hD hv (x:=x)
  have hh := strict_ae hg (ht.le.trans t.property.2) D hx hi
    (fun r => ⟨rate v (fun _ => r),rate_drift v _ _ hD hv⟩)
  filter_upwards [hh,hn] with w hs hn
  change (0,w) ∈ inside G x T ↔ _ at hs
  simp only [innerStrip,outerStrip,strip,Set.mem_inter_iff,Set.mem_setOf,add_zero,hs,
    outside_zero G x T hg.compact.isClosed ⟨_,hg.box⟩,le_iff_lt_or_eq,hn,or_false,and_self]

include hg in
omit [Fintype ι] in
theorem strip_whole :
    strip G x t i 2 = Wiener.reflectedEvent T G x := by
  exact Set.inter_eq_self_of_subset_left fun w hw => lt_of_le_of_lt (hg.cap _ (hw t) i)
    (by norm_num : (1:ℝ) < 2)

end RenewableSelfRevision.TraceWalk
