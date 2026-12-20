import RenewableSelfRevision.PeriodAudit.Column
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

variable {m h q : ℝ} {x : V}

theorem mixed_pos {U : M} (hs : PeriodAudit.strict U) (hx : base x)
    (i : Fin 2) : 0 < (U *ᵥ x) i := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rcases show 0 < x 0 ∨ 0 < x 1 from lt_or_lt_of_add_lt_add
      (show 0+0 < x 0+x 1 by simpa using hx.2.2) with ha|ha
  · exact add_pos_of_pos_of_nonneg (mul_pos (hs.1 _ _) ha) (mul_nonneg (hs.1 _ _).le hx.2.1)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (hs.1 _ _).le hx.1) (mul_pos (hs.1 _ _) ha)

theorem sandwich {U : M} (hs : PeriodAudit.strict U) (hx : base x) {l r : ℝ}
    (hcol : ∀ j, l < U 0 j / U 1 j ∧ U 0 j / U 1 j < r) :
    l < (U *ᵥ x) 0 / (U *ᵥ x) 1 ∧ (U *ᵥ x) 0 / (U *ᵥ x) 1 < r := by
  rw [lt_div_iff₀ (mixed_pos hs hx 1),div_lt_iff₀ (mixed_pos hs hx 1)]
  have he (f g : Fin 2 → ℝ) (hf : ∀ j, f j < g j) :
      f 0*x 0 + f 1*x 1 < g 0*x 0 + g 1*x 1 := by
    rcases show 0 < x 0 ∨ 0 < x 1 by by_contra! h; linarith [hx.2.2] with ha|ha
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right (hf _) ha)
        (mul_le_mul_of_nonneg_right (hf _).le hx.2.1)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (hf _).le hx.1)
      (mul_lt_mul_of_pos_right (hf _) ha)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_add,←mul_assoc]
  exact ⟨he (fun i => l*U 1 i) (U 0) (fun j => (lt_div_iff₀ (hs.1 _ _)).mp (hcol j).1),
    he (U 0) (fun i => r*U 1 i) (fun j => (div_lt_iff₀ (hs.1 _ _)).mp (hcol j).2)⟩

def swap (x : V) : V := ![x 1,x 0]
theorem reverse (m h q t : ℝ) (x : V) :
    swap (transfer m (-h) q t *ᵥ x) = transfer m h q t *ᵥ swap x := by
  funext i
  fin_cases i <;> simp [swap,transfer,Driver.time,Driver.rad,Matrix.mulVec,
    dotProduct,Fin.sum_univ_two] <;> ring

def axis (m h q t : ℝ) (x : V) :=
  (transfer m h q t *ᵥ x) 0 / (transfer m h q t *ᵥ x) 1

theorem uniform (m : ℝ) (hh : 0 < h) (hq : 0 < q) {l r : ℝ}
    (hl : l < (R h q+h)/q) (hr : (R h q+h)/q < r) :
    ∀ᶠ t in atTop, ∀ x : V, base x →
      axis m h q t x ∈ Ioo l r ∧
      (transfer m (-h) q t *ᵥ x) 1 / (transfer m (-h) q t *ᵥ x) 0 ∈ Ioo l r := by
  have good (j : Fin 2) := (ratio_column m hh hq j).eventually (Ioo_mem_nhds hl hr)
  filter_upwards [eventually_gt_atTop (0:ℝ),good 0,good 1] with t ht h0 h1
  have hs : PeriodAudit.strict (transfer m h q t) := Driver.interior ⟨hq,hq⟩ ht
  have hc : ∀ j, transfer m h q t 0 j / transfer m h q t 1 j ∈ Ioo l r := by
    intro j
    fin_cases j
    · exact h0
    exact h1
  intro x hx
  refine ⟨sandwich hs hx hc,?_⟩
  have hu : base (swap x) := ⟨hx.2.1,hx.1,by simpa [swap,add_comm] using hx.2.2⟩
  have hw := sandwich hs hu (l:=l) (r:=r) hc
  rw [←reverse] at hw
  exact hw

theorem align (m : ℝ) (hh : 0 < h) (hq : 0 < q) :
    ∀ᶠ t in atTop, ∀ x : V, base x → ∀ D : ℝ, 0 < D →
      (transfer m h q t *ᵥ x) 1 / D < (transfer m h q t *ᵥ x) 0 / D ∧
      (transfer m (-h) q t *ᵥ x) 0 / D < (transfer m (-h) q t *ᵥ x) 1 / D := by
  have hl : 1 < (R h q+h)/q := by rw [lt_div_iff₀ hq]; linarith [(radius hh hq).1]
  filter_upwards [uniform m hh hq hl (lt_add_one _),eventually_gt_atTop (0:ℝ)] with t h0 ht
  intro x hx D hD
  have hp := mixed_pos (U:=transfer m h q t) (Driver.interior ⟨hq,hq⟩ ht) hx 1
  have hn := mixed_pos (U:=transfer m (-h) q t) (Driver.interior ⟨hq,hq⟩ ht) hx 0
  rw [div_lt_div_iff_of_pos_right hD,div_lt_div_iff_of_pos_right hD]
  exact ⟨(one_lt_div hp).mp (h0 x hx).1.1,(one_lt_div hn).mp (h0 x hx).2.1⟩

end RenewableSelfRevision.PeriodAudit
