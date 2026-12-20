import RenewableSelfRevision.ReturnTime.Kernel
noncomputable section
namespace RenewableSelfRevision.ReturnTime.Chain
open Filter Set
open scoped ENNReal Classical
variable {S : Type*} (P : Chain S) (o : S)

def cost : ℕ → Mass S
  | 0 => 0
  | n+1 => cost n + avoid P o n

theorem finite_cost (n : ℕ) (i : S) : P.cost o n i < ⊤ := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost,Pi.add_apply,ENNReal.add_lt_top]
    exact ⟨ih,(P.unit o n i).trans_lt ENNReal.one_lt_top⟩

theorem shift (n : ℕ) {i : S} (hi : i ≠ o) :
    1+act P.K (P.cost o n) i = P.cost o n i + P.avoid o n i := by
  induction n with
  | zero => simp [cost,avoid,act,dot]
  | succ n ih =>
    rw [cost,act_add,Pi.add_apply,Pi.add_apply,← add_assoc,ih]
    conv_rhs => rhs;rw [avoid]
    simp only [if_neg hi]

theorem uniform (F : Finset S) :
    ∃ n, ∀ i ∈ F, P.avoid o n i < 1 := by
  choose t ht using P.chance o
  exact ⟨F.sup t,fun i hi =>
    lt_of_le_of_lt (P.monotone_avoid o (Finset.le_sup (f:=t) hi) i) (ht i)⟩

theorem factor {b u a : ℝ≥0∞} (hu : u < 1) (ha : b/(1-u) ≤ a) : b+a*u ≤ a := by
  have hh : 1-u ≠ 0 := (tsub_pos_of_lt hu).ne'
  have hl := (ENNReal.div_le_iff hh ((tsub_le_self).trans_lt ENNReal.one_lt_top).ne).mp ha
  have he := tsub_add_cancel_of_le hu.le
  exact (add_le_add_right hl (a*u)).trans_eq (by rw [←mul_add,he,mul_one])

theorem uniform_cost (F : Finset S) {b : ℝ≥0∞} (hb : b < ⊤) :
    ∃ (n : ℕ) (c : ℝ≥0∞), c < ⊤ ∧ ∀ i ∈ F, b+c*P.avoid o n i ≤ c := by
  obtain ⟨n,hn⟩ := P.uniform o F
  let k := fun i => b/(1-P.avoid o n i)
  refine ⟨n,∑ i ∈ F, k i,?_,fun i hi => factor (hn i hi)
    (Finset.single_le_sum (f:=k) (fun _ _ => zero_le _) hi)⟩
  apply ENNReal.sum_lt_top.mpr
  exact fun i hi => ENNReal.div_lt_top hb.ne (tsub_pos_of_lt (hn i hi)).ne'

end RenewableSelfRevision.ReturnTime.Chain
