import RenewableSelfRevision.Formation.Separation

noncomputable section
namespace RenewableSelfRevision.Tenure.Rivals
open Formation Set
open scoped Classical
variable {I : Type*} [Nonempty I] {ξ A T a h : ℝ} {D S b l : I → ℝ}

open Formation.Tenure

variable (m : Formation.Tenure ξ A T a h)
  (x : ∀ i, Formation.Tenure ξ (D i) (S i) (b i) (l i))
  (he : 0 < ξ)

omit [Nonempty I] in
include he x in
theorem ceiling : BddAbove (range fun i => threshold ξ (b i) (l i)) := by
  refine ⟨1/ξ,?_⟩
  rintro _ ⟨i,rfl⟩
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg he.le (x i).exit_nn)
  change threshold ξ (b i) (l i) ≤ 1/ξ
  rw [threshold,div_le_div_iff₀ hp he]
  linarith [(x i).denom]

include m he x in
theorem pointwise :
    (∀ i, S i < A) ↔
      (sSup (range fun i => threshold ξ (b i) (l i)) ≤ a ∧
        a ∉ range (fun i => threshold ξ (b i) (l i))) := by
  constructor
  · intro hs
    have hh (i : I) : threshold ξ (b i) (l i) < a := (m.compare (x i) he).1.mp (hs i)
    refine ⟨csSup_le (range_nonempty _) ?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (hh i).le
    rintro ⟨i,hi⟩
    exact (hh i).ne hi
  rintro ⟨hc,hn⟩ i
  have hr := mem_range_self (f:=fun j => threshold ξ (b j) (l j)) i
  exact (m.compare (x i) he).1.mpr (lt_of_le_of_ne
    ((le_csSup (ceiling x he) hr).trans hc) (fun hh => hn (hh ▸ hr)))

end RenewableSelfRevision.Tenure.Rivals
