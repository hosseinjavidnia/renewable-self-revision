import RenewableSelfRevision.Chamber.Instructions

/-! Rates at a fixed regime and predictor, before the stock and slot
guards. The copying distribution is a separate, fixed chemistry. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

structure Rates (I J : Type) where
  input : I → ℝ
  harm : J → I → ℝ
  repair : J → I → ℝ
  build : I → ℝ
  load : I → ℝ
  probe : I → ℝ
  success : I → ℝ
  quench : ℝ
  loss : I → ℝ
  discard : I → ℝ
  promote : I → ℝ
  rebuild : I → ℝ
  close : ℝ
  decay : ℝ
  fail : ℝ
  sense : ℝ

structure Kinetics (r : Rates I J) : Prop where
  input : ∀ i, 0 ≤ r.input i
  harm : ∀ j i, 0 ≤ r.harm j i
  repair : ∀ j i, 0 ≤ r.repair j i
  build : ∀ i, 0 ≤ r.build i
  load : ∀ i, 0 ≤ r.load i
  probe : ∀ i, 0 ≤ r.probe i
  success : ∀ i, 0 ≤ r.success i ∧ r.success i ≤ 1
  quench : 0 ≤ r.quench
  loss : ∀ i, 0 ≤ r.loss i
  discard : ∀ i, 0 ≤ r.discard i
  promote : ∀ i, 0 ≤ r.promote i
  rebuild : ∀ i, 0 ≤ r.rebuild i
  close : 0 ≤ r.close
  decay : 0 ≤ r.decay
  fail : 0 ≤ r.fail
  sense : 0 ≤ r.sense

variable (q : I → I → ℝ) (r : Rates I J) (u : Command) (c : I)

def rate : Label I J → ℝ
  | .input => r.input c
  | .harm j => r.harm j c
  | .repair j => r.repair j c
  | .copy i => if u = .build then r.build c * q c i else 0
  | .load i => if u = .load then r.load i else 0
  | .probe i b =>
    if u = .test then r.probe i * (if b then r.success i else 1-r.success i) else 0
  | .quench => if u = .quench then r.quench else 0
  | .loss i => r.loss i
  | .discard i => if u = .discard then r.discard i else 0
  | .promote i => if u = .promote then r.promote i else 0
  | .rebuild => if u = .rebuild then r.rebuild c else 0
  | .close => if u = .close then r.close else 0
  | .decay => r.decay
  | .fail => r.fail
  | .readout => if u = .sense then r.sense else 0

def hazard (C : Capacity I J) (p : Price I J O)
    (q : I → I → ℝ) (r : Rates I J) (u : Command) (x : State I J)
    (l : Label I J) : ℝ :=
  match x.active with
  | none => 0
  | some i => if Enabled C p ⟨x,i,.reaction l⟩ then rate q r u i l else 0

private theorem ite_nonneg {a b : ℝ} {e : Prop} [Decidable e]
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (if e then a else b) := by split <;> assumption

theorem rate_nn (hq : ∀ i j, 0 ≤ q i j) (h : Kinetics r) (l : Label I J) :
    0 ≤ rate q r u c l := by
  cases l with
  | input => exact h.input c
  | harm j => exact h.harm j c
  | repair j => exact h.repair j c
  | copy i => exact ite_nonneg (mul_nonneg (h.build c) (hq c i)) le_rfl
  | load i => exact ite_nonneg (h.load i) le_rfl
  | probe i b =>
    exact ite_nonneg (mul_nonneg (h.probe i) (ite_nonneg (h.success i).1
      (sub_nonneg.mpr (h.success i).2))) le_rfl
  | quench => exact ite_nonneg h.quench le_rfl
  | loss i => exact h.loss i
  | discard i => exact ite_nonneg (h.discard i) le_rfl
  | promote i => exact ite_nonneg (h.promote i) le_rfl
  | rebuild => exact ite_nonneg (h.rebuild c) le_rfl
  | close => exact ite_nonneg h.close le_rfl
  | decay => exact h.decay
  | fail => exact h.fail
  | readout => exact ite_nonneg h.sense le_rfl

theorem hazard_nn (hq : ∀ i j, 0 ≤ q i j) (h : Kinetics r) (l : Label I J) :
    0 ≤ hazard C p q r u x l := by
  unfold hazard
  split
  · exact le_rfl
  exact ite_nonneg (rate_nn _ _ _ _ hq h _) le_rfl

theorem hazard_pos {l : Label I J} (hp : 0 < hazard C p q r u x l) :
    ∃ i, Enabled C p ⟨x,i,.reaction l⟩ ∧ 0 < rate q r u i l := by
  unfold hazard at hp
  split at hp
  · exact absurd hp (lt_irrefl _)
  rename_i i _
  split at hp
  · exact ⟨i,by assumption,hp⟩
  exact absurd hp (lt_irrefl _)

theorem enabled_rate {l : Label I J} (ok : Enabled C p ⟨x,c,.reaction l⟩) :
    hazard C p q r u x l = rate q r u c l := by
  have he : x.active = some c := ok.token
  simp [hazard,he,ok]

theorem probe_sum (i : I) (h : ∀ b, Enabled C p ⟨x,c,.reaction (.probe i b)⟩) :
    hazard C p q r .test x (.probe i true) + hazard C p q r .test x (.probe i false)
      = r.probe i := by
  rw [enabled_rate q r _ c (h true),enabled_rate q r _ c (h false)]
  simp [rate,mul_sub]

end RenewableSelfRevision.Chamber
