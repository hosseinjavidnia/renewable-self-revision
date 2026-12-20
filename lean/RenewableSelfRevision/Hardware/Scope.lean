import RenewableSelfRevision.Hardware.Overlap

open Finset
noncomputable section
namespace RenewableSelfRevision.Hardware.Decision

/-- Two possible retained continuation classes. This example tests
the inference from scalar guards. It is not a new physical apparatus. -/
def two : Decision Bool Bool where
  choice _ := false
  next s a x := if a then
      if s then 0 else if x then 0.000003 else 0.79475
    else if s = x then (if s then 0.819 else 0.795) else 0
  nn := by intro s a x; split_ifs <;> norm_num

def pass : Decision Bool Bool where
  choice _ := false
  next s a x := if s = x ∧ ¬a then 1 else 0
  nn := by intro s a x;split <;> norm_num

theorem scalar_tests : Guards two pass .catalyst := by
  constructor
  · intro s
    cases s <;> norm_num [two,truthful,leaf,Formation.Plant.lower]
  · intro s a ha
    cases a
    · exact False.elim (ha rfl)
    cases s
    · right
      exact ⟨fun x => if x then 0 else 0.79475,0.00030,
        by intro i;cases i <;> norm_num [two],
        by intro i;cases i <;> norm_num [two],
        by norm_num,by norm_num [two,leaf],by norm_num [two,truthful,leaf]⟩
    left
    norm_num [two,leaf,maxOther]
  · intro s
    cases s <;> norm_num [two,pass,truthful,leaf,close,Formation.Plant.strong, Formation.Plant.upper]
  intro s a ha
  cases a
  · exact False.elim (ha rfl)
  cases s <;> norm_num [pass,leaf,material]

theorem retained (n : ℕ) :
    run two pass n false = (0.795:ℝ)^n ∧ run two pass n true = (0.819:ℝ)^n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,pow_succ',pow_succ']
    generalize hk : run two pass n = f at *
    norm_num [close,two,pass,truthful,leaf,ih.1,ih.2]

theorem repeated_reversal :
    two.leaf (run two pass 200) false false < two.leaf (run two pass 200) false true ∧
    two.leaf 1 false true < two.leaf 1 false false := by
  obtain ⟨hl,hu⟩ := retained 200
  generalize run two pass 200 = f at *
  norm_num [leaf,two,hl,hu]

end RenewableSelfRevision.Hardware.Decision
