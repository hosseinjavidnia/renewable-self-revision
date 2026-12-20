import RenewableSelfRevision.Verified.Heat.Source
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
/-! Passage from the weak Neumann form and the restriction and smoothing
theorems to a continuous-profile semigroup and its eigenfunctions. -/
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory Filter Set Topology Real

section Geometry
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) (U : Set X)

/-- The boundary receives no extra mass. -/
def domainMeasure : Measure (closure U) :=
  (m.restrict U).comap (Subtype.val : closure U → X)

theorem support [m.IsOpenPosMeasure] (ho : IsOpen U) :
    (domainMeasure m U).IsOpenPosMeasure := by
  constructor
  intro V hv hne
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp hv
  obtain ⟨x,hx⟩ := hne
  rw [← he] at hx
  have hn := mem_closure_iff.mp x.property O hO hx
  have H := MeasurableEmbedding.subtype_coe (isClosed_closure (s:=U)).measurableSet
  rw [domainMeasure,H.comap_apply,Measure.restrict_apply' ho.measurableSet]
  apply ne_of_gt
  refine lt_of_lt_of_le ((hO.inter ho).measure_pos m hn) (measure_mono ?_)
  intro y hy
  refine ⟨⟨⟨y,subset_closure hy.2⟩,?_,rfl⟩,hy.2⟩
  rw [← he]
  exact hy.1

theorem finite_domain [IsLocallyFiniteMeasure m] (hc : IsCompact (closure U)) :
    IsFiniteMeasure (domainMeasure m U) := by
  have H := MeasurableEmbedding.subtype_coe (isClosed_closure (s:=U)).measurableSet
  constructor
  rw [domainMeasure,H.comap_apply,Set.image_univ,Subtype.range_coe,
    Measure.restrict_apply isClosed_closure.measurableSet]
  exact lt_of_le_of_lt (measure_mono inter_subset_left) hc.measure_lt_top

end Geometry

abbrev Square {K : Type*} [MeasurableSpace K] (μ : Measure K) := Lp ℝ 2 μ

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]

def embed (μ : Measure K) [IsFiniteMeasure μ] : Profile K →L[ℝ] Square μ :=
  ContinuousMap.toLp 2 μ ℝ

theorem embedding [μ.IsOpenPosMeasure] : Function.Injective (embed μ) :=
  ContinuousMap.toLp_injective μ

/-- External data from the associated L² semigroup, the regularization in
the proof of Nittka 4.1 and the positive C₀ restriction of Nittka 4.3.
F represents H¹, E the space of square integrable gradients. -/
structure Restriction (μ : Measure K) [IsFiniteMeasure μ] (F E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : ℝ) where
  val : F → Square μ
  grad : F → E
  unit : F
  val_one : val unit = embed μ 1
  grad_one : grad unit = 0
  S : ℝ → Square μ →L[ℝ] Square μ
  S_zero : ∀ f, S 0 f = f
  S_comp : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ f, S s (S t f) = S (s+t) f
  S_cont : ∀ f, ContinuousOn (fun s => S s f) (Ici 0)
  form : ∀ u g, (∀ v, D * inner ℝ (grad u) (grad v) = -inner ℝ g (val v)) →
    HasDerivWithinAt (fun t => S t (val u)) g (Ici 0) 0
  smooth : ∀ f, ∃ w, embed μ w = S 1 f
  R : ℝ → Profile K →L[ℝ] Profile K
  restrict : ∀ t ≥ 0, ∀ f, embed μ (R t f) = S t (embed μ f)
  positive : ∀ t ≥ 0, ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ R t f x
  R_cont : ∀ f, ContinuousOn (fun t => R t f) (Ici 0)

namespace Restriction

variable {F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℝ} (A : Restriction μ F E D)

def Weak (u : F) (lam : ℝ) :=
  ∀ v, inner ℝ (A.grad u) (A.grad v) = lam * inner ℝ (A.val u) (A.val v)

theorem weak_unit : A.Weak A.unit 0 := by
  intro v
  simp [A.grad_one]

theorem orbit {u : F} {lam : ℝ} (he : A.Weak u lam) {t : ℝ} (ht : 0 ≤ t) :
    A.S t (A.val u) = exp (-(D*lam)*t) • A.val u := by
  let d := D*lam
  let g := A.val u
  have hd : HasDerivWithinAt (fun t => A.S t g) ((-d) • g) (Ici 0) 0 := by
    refine A.form u _ (fun v => ?_)
    rw [real_inner_smul_left,he v]
    unfold g d
    ring
  have move (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun r => A.S r g) ((-d) • A.S s g) (Ici s) s := by
    have hh : HasDerivWithinAt (fun r => A.S r g) ((-d) • g) (Ici 0) (s-s) := by
      rw [sub_self]
      exact hd
    have he' := hh.scomp (h:=fun r => r-s) s
      (((hasDerivAt_id' s).sub_const s).hasDerivWithinAt (s:=Ici s))
      (fun r hr => show (0:ℝ) ≤ r-s from sub_nonneg.mpr hr)
    rw [one_smul] at he'
    have hc := (A.S s).hasFDerivAt.comp_hasDerivWithinAt s he'
    rw [map_smul] at hc
    refine hc.congr (fun r hr => ?_) ?_
    · simp only [Function.comp_apply,A.S_comp s (r-s) hs (sub_nonneg.mpr hr),add_sub_cancel]
    · simp [A.S_zero]
  let w (s : ℝ) := exp (d*s) • A.S s g
  have hw : ContinuousOn w (Icc 0 t) :=
    (show Continuous (fun r => exp (d*r)) by fun_prop).continuousOn.smul
      ((A.S_cont g).mono Icc_subset_Ici_self)
  have hz (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt w 0 (Ici s) s := by
    have H := ((((hasDerivAt_id' s).const_mul d).exp).hasDerivWithinAt).smul (move s hs.1)
    convert H using 1
    module
  have H := constant_of_has_deriv_right_zero hw hz t (right_mem_Icc.mpr ht)
  simp only [w,A.S_zero,mul_zero,exp_zero,one_smul] at H
  calc
    _ = exp (-d*t) • (exp (d*t) • A.S t g) := by simp [smul_smul,← exp_add,g]
    _ = _ := by rw [H]

end Restriction
end RenewableSelfRevision.Neumann

