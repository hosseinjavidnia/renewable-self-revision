import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import RenewableSelfRevision.Learning.AFM
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open Module
open scoped RealInnerProductSpace
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem scalar {f : E → Y} {x : E} {J : E →L[ℝ] Y}
    (h : HasFDerivAt f J x) (g : E →L[ℝ] ℝ) :
    (∃ (l : Y → ℝ), DifferentiableAt ℝ l (f x) ∧ HasFDerivAt (l ∘ f) g x) ↔
      ∃ (y : Y →L[ℝ] ℝ), g = y.comp J := by
  constructor
  · rintro ⟨l,hl,hg⟩
    exact ⟨_,hg.unique (hl.hasFDerivAt.comp x h)⟩
  rintro ⟨y,rfl⟩
  exact ⟨y,y.hasFDerivAt.differentiableAt,y.hasFDerivAt.comp x h⟩

theorem scalarKernel (J : E →L[ℝ] Y) (g : Y →L[ℝ] ℝ) {v : E} (h : J v = 0) :
    (g.comp J) v = 0 := by simp [h]

theorem competing {g : ℝ} (hg : g ≠ 0) (t x : ℝ) (hx : x ≠ 0) :
    |g|^2/|g|^2 = 1 ∧ (1+(t+x) < 1+t ∨ 1-(t+x) < 1-t) := by
  refine ⟨div_self (by positivity),?_⟩
  rcases lt_or_gt_of_ne hx with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem cone {s t L r e G : ℝ} {a b : E →L[ℝ] ℝ} {x : E} (hr : ‖x‖ ≤ r)
    (hL : 0 ≤ L) (he : ‖b-a‖ ≤ e) (hG : G ≤ b x)
    (h : a x - L*‖x‖^2/2 ≤ t-s) : G-e*r-L*r^2/2 ≤ t-s := by
  have hh := (b-a).le_of_opNorm_le he x
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs,abs_le] at hh
  have he' := (norm_nonneg _).trans he
  have ht : L*‖x‖^2 ≤ L*r^2 := by gcongr
  linarith [hh.2,mul_le_mul_of_nonneg_left hr he']

variable [FiniteDimensional ℝ E]
theorem dimension {A B : Submodule ℝ E} (h : ∀ x ∈ A, x ∈ Bᗮ → x = 0) :
    finrank ℝ A ≤ finrank ℝ B := by
  have hz : A ⊓ Bᗮ = ⊥ := by
    refine le_bot_iff.mp ?_
    intro x hx
    exact (Submodule.mem_bot _).mpr (h x hx.1 hx.2)
  have he := Submodule.finrank_sup_add_finrank_inf_eq A Bᗮ
  rw [hz,finrank_bot] at he
  have hl := (A ⊔ Bᗮ).finrank_le
  have hr := B.finrank_add_finrank_orthogonal
  omega

variable {J K : E →L[ℝ] Y} {A B : Submodule ℝ E} {δ γ : ℝ}
theorem distinctRank (he : ‖J-K‖ ≤ δ) (hg : 2*δ < γ)
    (hJ : ∀ x ∈ A, γ*‖x‖ ≤ ‖J x‖) (h0 : ∀ x ∈ Aᗮ, J x = 0)
    (hK : ∀ x ∈ B, x ≠ 0 → δ*‖x‖ < ‖K x‖) (hl : ∀ x ∈ Bᗮ, ‖K x‖ ≤ δ*‖x‖) :
    finrank ℝ A = finrank ℝ B := by
  apply le_antisymm
  · apply dimension
    intro x hx hy
    by_contra hn
    have hu := (J-K).le_of_opNorm_le he x
    rw [ContinuousLinearMap.sub_apply] at hu
    linarith [hJ x hx,hl x hy,norm_sub_norm_le (J x) (K x),
      mul_lt_mul_of_pos_right hg (norm_pos_iff.mpr hn)]
  apply dimension
  intro x hx hy
  by_contra hn
  have hu := (J-K).le_of_opNorm_le he x
  rw [ContinuousLinearMap.sub_apply,h0 x hy,zero_sub,norm_neg] at hu
  exact (hK x hx hn).not_ge hu

omit [FiniteDimensional ℝ E] in
theorem leakage (he : ‖J-K‖ ≤ δ) {x : E} (hl : ‖K x‖ ≤ δ*‖x‖) :
    ‖J x‖ ≤ 2*δ*‖x‖ := by
  have hu := (J-K).le_of_opNorm_le he x
  rw [ContinuousLinearMap.sub_apply] at hu
  linarith [norm_sub_norm_le (J x) (K x)]

end RenewableSelfRevision.HistoricalFormation
