import RenewableSelfRevision.TraceFace.Lines

/-! Identification of the flux trace with ordinary transverse Lebesgue
integration of the squared endpoint. This includes the case of one
store, where the integral is evaluation at a single point. -/
noncomputable section
namespace RenewableSelfRevision.TraceFace
open Set MeasureTheory Filter Energy Topology
open scoped Classical RealInnerProductSpace
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)} {γ : ℝ} (hg : Joint.Geometry G γ)
    (g : Trial G) (i : ι)

include hg

theorem face_meas : MeasurableSet (face G i) :=
  hg.compact.measurableSet.preimage
    ((assemble i).measurable.comp (measurable_id.prodMk measurable_const))

theorem endpoint_memLp : MemLp (endpoint g i) 2 volume := by
  apply (memLp_two_iff_integrable_sq (endpoint_meas g i).aestronglyMeasurable).mpr
  have hi := (Lp.memLp (g.diff i)).integrable_mul (Lp.memLp g.amp)
  exact ((((measure i).integrable_comp_of_integrable hi).integral_prod_left).const_mul
    (-2:ℝ)).congr ((lines hg g i).mono fun _ h => h.2.2)

theorem surface_plane : surface g i = ∫ y, endpoint g i y ^ 2 := by
  change -2 * ⟪g.diff i,g.amp⟫ = _
  rw [Energy.inner_eq,split_integral i (f:=fun x => g.diff i x * g.amp x)
    ((Lp.memLp (g.diff i)).integrable_mul (Lp.memLp g.amp)),
    ← integral_const_mul]
  exact integral_congr_ae ((lines hg g i).mono fun _ h => h.2.2)

theorem surface_eq : surface g i = ∫ y in face G i, endpoint g i y ^ 2 := by
  rw [surface_plane hg g i]
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero
    ((endpoint_zero hg g i).mono fun y h hn => by simp [h hn])).symm

theorem surface_unique (u : Plane i → ℝ → ℝ)
    (hu : ∀ᵐ y ∂volume, Represents g i y (u y)) :
    surface g i = ∫ y in face G i, u y 0 ^ 2 := by
  rw [surface_eq hg g i]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [endpoint_eq hg g i,hu] with y he h
  rw [he _ h]

theorem strip :
    Tendsto (fun h => (∫ x in wall i h, g.amp x ^ 2)/h) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y in face G i, endpoint g i y ^ 2)) := by
  rw [← surface_eq hg g i]
  exact trace_observed (fun _ hx => hg.nn _ hx) g i

theorem singleton [Subsingleton ι] : surface g i = endpoint g i 0 ^ 2 := by
  haveI : IsEmpty (Rest i) := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
  have he : (volume : Measure (Plane i)) = Measure.dirac 0 :=
    Measure.pi_of_empty (fun _ : Rest i => (volume : Measure ℝ)) 0
  rw [surface_plane hg g i,he,integral_dirac]










end RenewableSelfRevision.TraceFace
