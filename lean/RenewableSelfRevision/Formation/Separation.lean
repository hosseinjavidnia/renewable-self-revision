import RenewableSelfRevision.Formation.Visits

open Set
noncomputable section
namespace RenewableSelfRevision.Formation.Tenure

def threshold (ξ a h : ℝ) := (a+h)/(1+ξ*h)

variable {ξ A T a h D S b l : ℝ}

theorem effective (m : Tenure ξ D S b l) (hξ : 0 < ξ) :
    S*(1-ξ*threshold ξ b l) = 1 := by
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hξ.le m.exit_nn)
  rw [m.formula.2,threshold]
  have hc := m.denom
  field_simp
  ring

theorem difference (m : Tenure ξ A T a h) (m' : Tenure ξ D S b l) (hξ : 0 < ξ) :
    A - S = ξ*A*S*(a-threshold ξ b l) := by
  have he : A*(1-ξ*a) = 1 := by linarith [m.return_eq]
  have he' := effective m' hξ
  linarith [congrArg (fun x => S*x) he,congrArg (fun x => A*x) he']

theorem uniform {I : Type*} [Nonempty I] {D S b l : I → ℝ}
    (m : Tenure ξ A T a h) (f : ∀ i, Tenure ξ (D i) (S i) (b i) (l i))
    (hξ : 0 < ξ) (hb : ∀ i, 0 ≤ b i) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ i, S i + δ ≤ A) ↔
      sSup (Set.range (fun i => threshold ξ (b i) (l i))) < a := by
  let g := fun i => threshold ξ (b i) (l i)
  have he (i : I) := difference m (f i) hξ
  have ha := m.active_pos
  have h1 (i : I) : 1 ≤ S i := by
    have hu := f i
    have hv := hu.active_pos
    linarith [hu.return_eq, hu.total_eq,mul_nonneg (mul_pos hξ hv).le (hb i),
      mul_nonneg (mul_pos hξ hv).le hu.exit_nn]
  constructor
  · rintro ⟨δ,hδ,hd⟩
    have h : ∀ i, g i ≤ a - δ/(ξ*A*A) := by
      intro i
      rw [le_sub_comm,div_le_iff₀ (by positivity)]
      have hp : g i < a := (m.compare (f i) hξ).1.mp (by linarith [hd i])
      have hu := mul_le_mul_of_nonneg_left (show S i ≤ A by linarith [hd i]) (mul_pos hξ ha).le
      have hi : A - S i = ξ*A*S i*(a-g i) := he i
      linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hp.le),hi,hd i]
    exact lt_of_le_of_lt (csSup_le (range_nonempty g) (by rintro _ ⟨i,rfl⟩; exact h i))
      (sub_lt_self _ (by positivity))
  intro hg
  have hu : BddAbove (range g) := by
    refine ⟨1/ξ,?_⟩
    rintro _ ⟨i,rfl⟩
    have hi := effective (f i) hξ
    have hp := pos_of_mul_pos_right (show 0 < S i*(1-ξ*g i) from hi.symm ▸ one_pos) (by linarith [h1 i])
    exact (le_div_iff₀' hξ).mpr (by linarith)
  refine ⟨ξ*A*(a-sSup (range g)),mul_pos (mul_pos hξ ha) (sub_pos.mpr hg),?_⟩
  intro i
  have h2 := le_csSup hu (mem_range_self i)
  have h3 := le_mul_of_one_le_right (mul_pos hξ ha).le (h1 i)
  have h4 := mul_le_mul h3 (sub_le_sub_left h2 a) (sub_nonneg.mpr hg.le)
    ((mul_pos hξ ha).le.trans h3)
  have hi : A - S i = ξ*A*S i*(a-g i) := he i
  linarith

end RenewableSelfRevision.Formation.Tenure
