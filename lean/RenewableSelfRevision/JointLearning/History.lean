import RenewableSelfRevision.JointLearning.Hidden
import RenewableSelfRevision.Response.Matched
import RenewableSelfRevision.Learning.Support
import RenewableSelfRevision.Predictor.Uniform

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor RenewableSelfRevision.Commit RenewableSelfRevision.Response.Matched MeasureTheory ProbabilityTheory

variable {Y I : Type} [Fintype I] [Fintype Y]

/-- Every report stream forming the table consists of observable outputs only.
The existence of compatible hidden histories is proved afterwards. The
lineage operations may have different laws for different latent histories. -/
theorem acquired (C : I → Cell Y) (v : I → Y → ℝ)
    (hv : ∀ i j, |v i j| ≤ 1) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (ha : δ ∈ Set.Ioc 0 1) (ht : Fintype.card I*δ < 1)
    (live : I → Fin n → Bool × Bool × Y → List Leg) :
    ∃ y : I → Fin n → Y,
      (∀ i, |((C i).instrument (v i) (hv i)).average (y i) -
        ((C i).instrument (v i) (hv i)).value| ≤ Learning.radius δ n) ∧
      ∀ i, ∃ x : Fin n → Bool × Bool × Y,
        (∀ j, (x j).2.1 = true ∧ (x j).2.2 = y i j) ∧
        0 < (∏ j, (C i).law (x j)) * ∏ j, readyMass (live i j (x j)) := by
  let D := fun i => (C i).instrument (v i) (hv i)
  obtain ⟨y,hy,hp⟩ := attained D hn ha ht
  refine ⟨y,hy,fun i => ?_⟩
  have hh : 0 < (D i).probability (y i) := by
    refine (((D i).normalized n).nn _).lt_of_ne (Ne.symm (fun h => hp.ne' ?_))
    exact prod_eq_zero (mem_univ i) h
  obtain ⟨x,hx,hx'⟩ := (C i).actual (v i) (hv i) (y i) hh
  exact ⟨x,hx,mul_pos hx' (prod_pos (fun _ _ => (path_mass _).1))⟩

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {η n : ℝ} [IsProbabilityMeasure μ]

theorem six (T : Fin 6 → Assay μ F) (ha : 0 < η) (hb : η ≤ 1) (hn : 0 < n) :
    μ.real (⋃ i, miss (T i) n (sqrt (log (12/η)/(2*n)))) ≤ η := by
  have hh := finite_checks T ha hb hn
  norm_num [missFamily,fixedRadius] at hh
  exact hh

theorem separate {x y u v g e : ℝ} (hh : g ≤ x-y) (hg : 4*e < g)
    (hx : |u-x| ≤ e) (hy : |v-y| ≤ e) : v+e < u-e := by
  linarith [(abs_le.mp hx).1,(abs_le.mp hy).2]

theorem paid_four {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {H D G : Set X} {r t : X → Y} {l : List (Kernel X X)} {p : List (Kernel Y Y)}
    {A : Set Y} {μ : Measure X} {ν : Measure Y}
    (hs : Learning.Supports H r l p D t) (hA : MeasurableSet A) (hG : MeasurableSet G)
    (hend : D ∩ t ⁻¹' A ⊆ G)
    (hinit : ∀ B : Set Y, MeasurableSet B → 0 < ν B → 0 < μ (H ∩ r ⁻¹' B))
    [IsProbabilityMeasure (Learning.forward p ν)] (E : Fin 4 → Set Y)
    (hh : Aᶜ ⊆ ⋃ j, E j) (he : ∀ j, (Learning.forward p ν).real (E j) ≤ η)
    (ha : η < 1/10) :
    1-4*η ≤ (Learning.forward p ν).real A ∧ 0 < Learning.forward l μ G := by
  have hb := (measureReal_mono (μ:=Learning.forward p ν) hh).trans
    ((measureReal_iUnion_fintype_le E).trans (sum_le_sum (fun j _ => he j)))
  have hu := measureReal_union_le (μ:=Learning.forward p ν) A Aᶜ
  rw [Set.union_compl_self,measureReal_univ_eq_one] at hu
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hb
  have hp : 0 < (Learning.forward p ν).real A := by linarith
  exact ⟨by linarith,Learning.lift_funded hs hA hG hend hinit (ENNReal.toReal_pos_iff.mp hp).1⟩

end RenewableSelfRevision.JointLearning
