import RenewableSelfRevision.TraceFace.Primitive
import RenewableSelfRevision.TraceFace.Interval
import RenewableSelfRevision.TraceFace.Split

/-! Slice the amplitude along positive coordinate lines. For almost
every transverse point the continuous representative is unique. -/
noncomputable section
namespace RenewableSelfRevision.TraceFace
open Set MeasureTheory Filter Energy
open scoped Classical
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)} {γ : ℝ} (hg : Joint.Geometry G γ)
    (g : Trial G) (i : ι)

/-- Ordinary face in the transverse coordinates. -/
def face (G : Set (ι → ℝ)) (i : ι) := {y : Plane i | put i y 0 ∈ G}

/-- Candidate continuous representative on a nonnegative coordinate line. -/
def line (g : Trial G) (i : ι) (y : Plane i) := tail (fun r => g.diff i (put i y r))

/-- Endpoint of the continuous representative, defined without evaluating
the L² amplitude on a null face. -/
def endpoint (g : Trial G) (i : ι) (y : Plane i) := line g i y 0

def Represents (g : Trial G) (i : ι) (y : Plane i) (u : ℝ → ℝ) :=
  ContinuousOn u (Ici 0) ∧ (∀ᵐ r : ℝ ∂volume, 0 ≤ r → g.amp (put i y r) = u r)

theorem unique {y : Plane i} {u w : ℝ → ℝ}
    (hu : Represents g i y u) (hw : Represents g i y w) : EqOn u w (Ici 0) := by
  refine Measure.eqOn_of_ae_eq (μ:=volume) ?_ hu.1 hw.1 (by simp)
  filter_upwards [ae_restrict_of_ae hu.2,ae_restrict_of_ae hw.2,
    ae_restrict_mem measurableSet_Ici] with r h1 h2 hr
  exact (h1 hr).symm.trans (h2 hr)

theorem endpoint_meas : StronglyMeasurable (endpoint g i) := by
  have hm : StronglyMeasurable
      (Function.uncurry (fun y r => g.diff i (put i y r))) :=
    (Lp.stronglyMeasurable _).comp_measurable (assemble i).measurable
  exact (hm.integral_prod_right (ν:=volume.restrict (Ioi (0:ℝ)))).neg

include hg

theorem lines : ∀ᵐ y : Plane i ∂volume,
    Represents g i y (line g i y) ∧
    (∀ r : ℝ, 0 ≤ r → put i y r ∉ G → line g i y r = 0) ∧
    -2 * (∫ r, g.diff i (put i y r) * g.amp (put i y r)) = endpoint g i y ^ 2 := by
  filter_upwards [slice_ae i (support hg g i),slice_ae i g.support,
    slice_ae i (pointwise hg g i),slice_int i (integrable_cut _ (support hg g i) hg.compact)]
    with y hs hf hp hi
  let d := fun r => g.diff i (put i y r)
  have hc : ∀ᵐ r ∂volume, 1 < r → d r = 0 := by
    filter_upwards [hs] with r h hr
    exact h (fun hn => hr.not_ge (by simpa using hg.cap _ hn i))
  have hz : ∀ᵐ r ∂volume, r < 0 → d r = 0 := by
    filter_upwards [hs] with r h hr
    exact h (fun hn => hr.not_ge ((put_nn i y r).mp (hg.nn _ hn)).2)
  have ho (r : ℝ) (hr : 0 ≤ r) (hn : put i y r ∉ G) : line g i y r = 0 := by
    have hh : ∀ᵐ s ∂volume.restrict (Ioi r), d s = 0 := by
      filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Ioi] with s h h'
      apply h
      intro hm
      exact hn (hg.down _ hm _ ((put_nn i y r).mpr
        ⟨((put_nn i y s).mp (hg.nn _ hm)).1,hr⟩) (put_mono i y (le_of_lt h')))
    change -(∫ s in Ioi r, d s) = 0
    rw [integral_eq_zero_of_ae hh,neg_zero]
  have hw : ∀ᵐ r : ℝ ∂volume, 0 ≤ r → g.amp (put i y r) = tail d r := by
    filter_upwards [hp,hf] with r h1 h2 hr
    by_cases h : 0 ≤ put i y r
    · rw [h1 h,tail_window hc hr]
      simp only [sweep,put_add,d]
    have hn : put i y r ∉ G := by exact fun hm => h (hg.nn _ hm)
    exact (h2 hn).trans (ho r hr hn).symm
  exact ⟨⟨tail_continuous hi hc,hw⟩,ho,tail_flux hi hz hw⟩

theorem endpoint_zero :
    ∀ᵐ y : Plane i ∂volume, y ∉ face G i → endpoint g i y = 0 :=
  (lines hg g i).mono fun _ h => h.2.1 0 le_rfl

theorem endpoint_eq : ∀ᵐ y : Plane i ∂volume, ∀ u, Represents g i y u → endpoint g i y = u 0 :=
  (lines hg g i).mono fun _ h _ hu => unique g i h.1 hu (mem_Ici.mpr le_rfl)

end RenewableSelfRevision.TraceFace
