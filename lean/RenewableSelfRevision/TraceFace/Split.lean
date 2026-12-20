import RenewableSelfRevision.Energy.Sobolev
import RenewableSelfRevision.Joint.Pressure

/-! Lebesgue measure splits into a transverse product measure and one
ordinary length measure. The transverse type can be empty. -/
noncomputable section
namespace RenewableSelfRevision.TraceFace
open Set MeasureTheory Filter
open scoped Classical
variable {ι : Type*} (i : ι)

/-- Coordinates remaining on the full-stock face for coordinate i. -/
abbrev Rest (i : ι) := { j : ι // j ≠ i }
abbrev Plane (i : ι) := Rest i → ℝ

def assemble (i : ι) : Plane i × ℝ ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique
      (fun _ : { j : ι // j = i } => ℝ)).symm (MeasurableEquiv.refl (Plane i))).trans
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)).symm)

def put (i : ι) (y : Plane i) (r : ℝ) : ι → ℝ := assemble i (y,r)

@[simp] theorem put_apply (y : Plane i) (r : ℝ) : put i y r i = r := by
  change (Equiv.piEquivPiSubtypeProd (fun j => j = i) (fun _ : ι => ℝ)).symm
    (fun _ => r,y) i = r
  simp [Equiv.piEquivPiSubtypeProd_symm_apply]

theorem put_other (y : Plane i) (r : ℝ) {j : ι} (h : j ≠ i) :
    put i y r j = y ⟨j,h⟩ := by
  change (Equiv.piEquivPiSubtypeProd (fun j => j = i) (fun _ : ι => ℝ)).symm
    (fun _ => r,y) j = _
  simp [Equiv.piEquivPiSubtypeProd_symm_apply,h]

theorem put_add (y : Plane i) (r s : ℝ) : put i y r + Pi.single i s = put i y (r+s) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [put_other i _ _ h,Pi.single_eq_of_ne h]

theorem put_mono (y : Plane i) {r s : ℝ} (h : r ≤ s) : put i y r ≤ put i y s := by
  intro j
  by_cases hj : j = i
  · subst j; simpa using h
  simp [put_other i _ _ hj]

theorem put_nn (y : Plane i) (r : ℝ) : 0 ≤ put i y r ↔ 0 ≤ y ∧ 0 ≤ r := by
  constructor
  · intro h
    exact ⟨fun j => by simpa [put_other i _ _ j.2] using h j.1, by simpa using h i⟩
  rintro ⟨hy,hr⟩ j
  by_cases hj : j = i
  · subst j; simpa using hr
  rw [put_other i _ _ hj]
  exact hy ⟨j,hj⟩

variable [Fintype ι]

theorem measure (i : ι) : MeasurePreserving (assemble i) (volume.prod volume) volume := by
  have ht := (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ)
    (fun j => j = i)).symm _
  have hs := (volume_preserving_piUnique (fun _ : { j : ι // j = i } => ℝ)).symm _
  have hm := (hs.prod (MeasurePreserving.id (volume : Measure (Plane i)))).comp
    (Measure.measurePreserving_swap (μ:= (volume : Measure (Plane i))) (ν:= (volume : Measure ℝ)))
  apply ht.comp (β:=({j : ι // j=i} → ℝ) × Plane i)
  convert hm using 1
  rw [Measure.volume_eq_prod]
  congr 4
  apply Subsingleton.elim

theorem slice_ae {p : (ι → ℝ) → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ y : Plane i ∂volume, ∀ᵐ r : ℝ ∂volume, p (put i y r) :=
  Measure.ae_ae_of_ae_prod ((measure i).quasiMeasurePreserving.ae hp)

theorem slice_int {f : (ι → ℝ) → ℝ} (hf : Integrable f volume) :
    ∀ᵐ y : Plane i ∂volume, Integrable (fun r => f (put i y r)) volume :=
  ((measure i).integrable_comp_of_integrable hf).prod_right_ae

theorem split_integral {f : (ι → ℝ) → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = ∫ y, ∫ r, f (put i y r) :=
  ((measure i).integral_comp' f).symm.trans
    (integral_prod (f ∘ assemble i) ((measure i).integrable_comp_of_integrable hf))

end RenewableSelfRevision.TraceFace
