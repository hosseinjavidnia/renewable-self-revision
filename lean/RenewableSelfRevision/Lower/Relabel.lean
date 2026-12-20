import RenewableSelfRevision.Lower.Conclude

/-! The support split is just a permutation of the original physical tests.
Each reserve retains precisely its own list, including its order. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Reserve
variable {S A κ ι ι' E W : Type*} [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (Q : Law S A) (Y : S → A → E) (L : κ → S → A → List ℝ)
  (P : E →L[ℝ] W) (R : ι → S → A → List ℝ)
  (e : ι' ≃ ι) {D : Set (ι → ℝ)}
  {F : ℝ → ℝ → S → List A → Prop} {B B' : ℝ}

theorem relabel_region {v : ι' → ℝ} {w : ι → ℝ}
    (hv : inRegion {g | g ∘ e.symm ∈ D} B v) (hw : ∀ j, w j = v (e.symm j)) :
    inRegion D B w := by
  obtain ⟨g,hg,h⟩ := hv
  exact ⟨g ∘ e.symm,hg,fun j => (hw j).trans (h (e.symm j))⟩

theorem relabel_test {i : S} {w : List A}
    (h : Q.everyStep (R ∘ e) (inRegion {g | g ∘ e.symm ∈ D} B) 0 i w) :
    Q.everyStep R (inRegion D B) 0 i w := by
  constructor
  · intro a b he
    refine relabel_region e (h.1 a b he) (fun j => ?_)
    simp [balances]
  · intro u a v he k
    refine relabel_region e (h.2 u a v he (k ∘ e)) (fun j => ?_)
    simp [inside,balances]

theorem relabel_sufficient (h : sufficient Q Y L P R D F B B') :
    sufficient Q Y L P (R ∘ e) {g | g ∘ e.symm ∈ D} F B B' := by
  intro ε hε i w ha hm hl hr he
  refine h ε hε i w ha hm hl (fun j => ?_) (relabel_test Q R e he)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hr (e.symm j)

end RenewableSelfRevision.Lower
