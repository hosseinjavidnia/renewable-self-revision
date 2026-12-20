import RenewableSelfRevision.Trace.Covariance

/-! Boundary penalty and the extra-cost criterion for the actual marked
edge law. The single analytic input is the shifted energy identity. -/
noncomputable section
namespace RenewableSelfRevision.Trace
open Markov Markov.Law Coefficient Lower Multiplier
open scoped InnerProductSpace Classical

variable {F S A E V ι : Type*} [Fintype S] [Fintype A] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (P : E →L[ℝ] V)

variable (G : Set (ι → ℝ)) (D : Data F ι) {γ : ℝ}

def Resolves : Prop :=
  ∀ z, IsGLB (Set.range (shifted D (variance Q o Y ℓ) (Joint.cross Q o Y ℓ P z)))
    (Joint.loss Q o Y ℓ G (Joint.cross Q o Y ℓ P z))

theorem dual_eq (h : Independent Q o Y ℓ) (z : V) (f : F) :
    dual D (transpose Q o Y ℓ P) (remaining Q o Y ℓ P) z f =
      shifted D (variance Q o Y ℓ) (Joint.cross Q o Y ℓ P z) f - Joint.markVariance Q o Y P z/2 := by
  rw [dual,transpose_eval,residual_norm Q o Y ℓ P h,shifted]
  rw [show (∑ i, D.trace f i * Joint.cross Q o Y ℓ P z i) =
    ∑ i, Joint.cross Q o Y ℓ P z i * D.trace f i from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem dual_glb (h : Independent Q o Y ℓ) (hr : Resolves Q o Y ℓ P G D) (z : V) :
    IsGLB (Set.range (dual D (transpose Q o Y ℓ P) (remaining Q o Y ℓ P) z))
      (Joint.loss Q o Y ℓ G (Joint.cross Q o Y ℓ P z) - Joint.markVariance Q o Y P z/2) := by
  constructor
  · rintro _ ⟨f,rfl⟩
    rw [dual_eq Q o Y ℓ P D h]
    exact sub_le_sub ((hr z).1 (Set.mem_range_self f)) le_rfl
  · intro a ha
    rw [le_sub_iff_add_le]
    apply (hr z).2
    rintro _ ⟨f,rfl⟩
    rw [← le_sub_iff_add_le,← dual_eq Q o Y ℓ P D h]
    exact ha (Set.mem_range_self f)

variable [MeasurableSpace E] [BorelSpace E]

theorem formula (hg : Joint.Geometry G γ) (h : Independent Q o Y ℓ)
    (hr : Resolves Q o Y ℓ P G D) :
    IsLeast (values D (transpose Q o Y ℓ P) (remaining Q o Y ℓ P))
      (Joint.cost Q o Y P ℓ G) := by
  rw [Joint.formula Q o Y ℓ P G hg]
  exact reduction D _ _ (dual_glb Q o Y ℓ P G D h hr)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
theorem unpriced (hr : Resolves Q o Y ℓ P G D) {g : F} (h0 : ground D g) :
    Joint.loss Q o Y ℓ G 0 = D.energy g := by
  have he : Joint.cross Q o Y ℓ P 0 = 0 := by
    funext i
    rw [← rows_price,map_zero,inner_zero_right]
    rfl
  have hu := hr 0
  rw [he] at hu
  have hb : shifted D (variance Q o Y ℓ) 0 = D.energy := by
    funext f
    simp [shifted]
  rw [hb] at hu
  exact le_antisymm (hu.1 (Set.mem_range_self g)) (hu.2 (by rintro _ ⟨f,rfl⟩; exact h0 f))

theorem criterion (hg : Joint.Geometry G γ) (h : Independent Q o Y ℓ)
    (hr : Resolves Q o Y ℓ P G D) {g : F} (h0 : ground D g)
    (hu : ∀ f, ground D f → D.trace f = D.trace g) :
    Joint.cost Q o Y P ℓ G = Joint.loss Q o Y ℓ G 0 ↔
      transpose Q o Y ℓ P (D.trace g) = 0 := by
  rw [unpriced Q o Y ℓ P G D hr h0]
  exact no_extra D _ _ (formula Q o Y ℓ P G D hg h hr) h0 hu




end RenewableSelfRevision.Trace
