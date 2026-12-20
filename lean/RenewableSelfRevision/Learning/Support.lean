import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
For finite paid plans, all latent variables, physical state and retained data
can be coordinates of a single measurable state. Kernels may lose mass.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RenewableSelfRevision.Learning

variable {X : Type*} [MeasurableSpace X]

/-- Initial law followed by the physical kernels in chronological order. -/
noncomputable def forward : List (Kernel X X) → Measure X → Measure X
  | [], μ => μ
  | K :: l, μ => forward l (μ.bind K)

/-- Positive transition support preimages, starting at the terminal set. -/
def backward : List (Kernel X X) → Set X → Set X
  | [], G => G
  | K :: l, G => {x | 0 < K x (backward l G)}

theorem backward_measurable (l : List (Kernel X X)) {G : Set X} (hG : MeasurableSet G) :
    MeasurableSet (backward l G) := by
  induction l with
  | nil => exact hG
  | cons K l ih => exact measurableSet_lt measurable_const (K.measurable_coe ih)

theorem funded_iff (l : List (Kernel X X)) (μ : Measure X) {G : Set X} (hG : MeasurableSet G) :
    0 < forward l μ G ↔ 0 < μ (backward l G) := by
  induction l generalizing μ with
  | nil => rfl
  | cons K l ih =>
    have hm := backward_measurable l hG
    rw [forward, ih, Measure.bind_apply hm K.measurable.aemeasurable,
      lintegral_pos_iff_support (K.measurable_coe hm)]
    simp only [backward, Function.support, pos_iff_ne_zero]

/-- The state constraint H need only hold after the live transition on this plan.
No product of marginal reach probabilities appears. -/
theorem backward_retained (l : List (Kernel X X)) (H G : Set X)
    (hstep : ∀ K ∈ l, ∀ x ∈ H, 0 < K x H) (hgoal : H ⊆ G) :
    H ⊆ backward l G := by
  induction l with
  | nil => exact hgoal
  | cons K l ih =>
    intro x hx
    apply lt_of_lt_of_le (hstep K (by simp) x hx)
    exact measure_mono (ih fun Q hQ => hstep Q (by simp [hQ]))


variable {Y : Type*} [MeasurableSpace Y]

/-- At each step an actual transition carries positive probability into the next
admissible live set whenever the proposed subset of the next retained data has
positive potential probability. A time or rate window can be encoded in H'. -/
inductive Supports : Set X → (X → Y) → List (Kernel X X) → List (Kernel Y Y) →
    Set X → (X → Y) → Prop
  | stop (H : Set X) (r : X → Y) : Supports H r [] [] H r
  | step {H H' D : Set X} {r r' t : X → Y} {K : Kernel X X} {P : Kernel Y Y}
      {l : List (Kernel X X)} {p : List (Kernel Y Y)}
      (hs : ∀ x ∈ H, ∀ B : Set Y, MeasurableSet B → 0 < P (r x) B →
        0 < K x (H' ∩ r' ⁻¹' B)) (tail : Supports H' r' l p D t) :
      Supports H r (K :: l) (P :: p) D t

theorem support_lift {H D G : Set X} {r t : X → Y} {l : List (Kernel X X)}
    {p : List (Kernel Y Y)} {A : Set Y} (hs : Supports H r l p D t)
    (hA : MeasurableSet A) (hG : D ∩ t ⁻¹' A ⊆ G) :
    H ∩ r ⁻¹' backward p A ⊆ backward l G := by
  induction hs with
  | stop => exact hG
  | @step H H' D r r' t K P l p hstep _ ih =>
    rintro x ⟨hx, hx'⟩
    exact lt_of_lt_of_le (hstep x hx _ (backward_measurable p hA) hx') (measure_mono (ih hG))

theorem lift_funded {H D G : Set X} {r t : X → Y} {l : List (Kernel X X)}
    {p : List (Kernel Y Y)} {A : Set Y} {μ : Measure X} {ν : Measure Y}
    (hs : Supports H r l p D t) (hA : MeasurableSet A) (hG : MeasurableSet G)
    (hend : D ∩ t ⁻¹' A ⊆ G)
    (hinit : ∀ B : Set Y, MeasurableSet B → 0 < ν B → 0 < μ (H ∩ r ⁻¹' B))
    (hpos : 0 < forward p ν A) : 0 < forward l μ G := by
  rw [funded_iff _ _ hG]
  rw [funded_iff _ _ hA] at hpos
  exact lt_of_lt_of_le (hinit _ (backward_measurable p hA) hpos)
    (measure_mono (support_lift hs hA hend))


/-- The index ranges over permitted plans, allowing each plan its own finite
resources and initial law. The goal can depend on the plan as well. -/
theorem arbitrary_precision_iff {ι : Type*} (plan : ι → List (Kernel X X))
    (μ : ι → Measure X) (G : ι → ℝ → Set X)
    (hG : ∀ i ε, 0 < ε → MeasurableSet (G i ε)) (hm : ∀ i, Monotone (G i)) :
    (∀ ε > (0 : ℝ), ∃ i, 0 < forward (plan i) (μ i) (G i ε)) ↔
    (∀ n : ℕ, ∃ i, 0 < μ i (backward (plan i) (G i (1 / (n + 1 : ℝ))))) := by
  constructor
  · intro h n
    have hn : 0 < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨i, hi⟩ := h _ hn
    exact ⟨i, (funded_iff _ _ (hG i _ hn)).mp hi⟩
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi⟩ := h n
    have hp : 0 < 1 / (n + 1 : ℝ) := by positivity
    exact ⟨i, lt_of_lt_of_le ((funded_iff _ _ (hG i _ hp)).mpr hi)
              (measure_mono (hm i hn.le))⟩

end RenewableSelfRevision.Learning
