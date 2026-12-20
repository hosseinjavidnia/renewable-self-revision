import RenewableSelfRevision.Formation.Transfer

open Finset
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- S contains the paid history including the genuine bit. A indexes
the distinct executable commands (including a lost branch valued at zero).
The substochastic row ends at the next live decision or at the target. -/
structure Decision (S A : Type*) where
  choice : S → A
  next : S → A → S → ℝ
  nn : ∀ s a x, 0 ≤ next s a x

namespace Decision

variable {S A : Type*} [Fintype S] [Fintype A]

/-- At each history the attacker can choose a lottery of commands.
A binding guard which changes the command is recorded in this lottery.
Extra destruction of paths can only reduce an individual transition. -/
structure Alter (D : Decision S A) where
  K : S → A → ℝ
  tick : S → A → S → ℝ
  nn : ∀ s a, 0 ≤ K s a
  total : ∀ s, ∑ a, K s a = 1
  nonneg : ∀ s a x, 0 ≤ tick s a x
  guard : ∀ s a x, tick s a x ≤ D.next s a x

variable (D : Decision S A)

def leaf (v : S → ℝ) (s : S) (a : A) := ∑ x, D.next s a x * v x
def truthful (v : S → ℝ) (s : S) := D.leaf v s (D.choice s)
def strict (v : S → ℝ) := ∀ s a, a ≠ D.choice s → D.leaf v s a < D.truthful v s

variable {D} (k : D.Alter)

def Alter.row (v : S → ℝ) (s : S) (a : A) := ∑ x, k.tick s a x * v x
def Alter.eval (v : S → ℝ) (s : S) := ∑ a, k.K s a * k.row v s a
def Alter.loss (v : S → ℝ) (s : S) :=
  ∑ a, k.K s a * (D.truthful v s - D.leaf v s a)

variable {v w : S → ℝ} {s : S}

theorem Alter.guard_bound (hv : 0 ≤ v) (hw : w ≤ v) (s : S) (a : A) :
    k.row w s a ≤ D.leaf v s a := by
  apply sum_le_sum
  intro x _
  exact (mul_le_mul_of_nonneg_left (hw x) (k.nonneg s a x)).trans
    (mul_le_mul_of_nonneg_right (k.guard s a x) (hv x))

theorem Alter.difference (v w : S → ℝ) (s : S) :
    D.truthful v s - k.eval w s = k.loss v s +
      ∑ a, k.K s a * (D.leaf v s a - k.row w s a) := by
  rw [loss,eval,←sum_add_distrib]
  simp_rw [← mul_add,sub_add_sub_cancel, mul_sub]
  rw [sum_sub_distrib,←sum_mul,k.total,one_mul]

theorem Alter.intervention (hv : 0 ≤ v) (hw : w ≤ v) (h : D.strict v) (s : S) :
    0 ≤ k.loss v s ∧ k.loss v s ≤ D.truthful v s - k.eval w s := by
  rw [k.difference]
  constructor
  · refine sum_nonneg fun a _ => mul_nonneg (k.nn s a) (sub_nonneg.mpr ?_)
    by_cases ha : a = D.choice s
    · rw [ha];exact le_rfl
    exact (h s a ha).le
  exact le_add_of_nonneg_right (sum_nonneg fun a _ =>
    mul_nonneg (k.nn s a) (sub_nonneg.mpr (k.guard_bound hv hw s a)))

theorem Alter.immediate (h : D.strict v) {a : A} (ha : a ≠ D.choice s)
    (hp : 0 < k.K s a) : 0 < k.loss v s := by
  apply sum_pos'
  · intro b _
    refine mul_nonneg (k.nn s b) (sub_nonneg.mpr ?_)
    by_cases hb : b = D.choice s
    · rw [hb];exact le_rfl
    exact (h s b hb).le
  exact ⟨a,mem_univ _,mul_pos hp (sub_pos.mpr (h s a ha))⟩

theorem Alter.later (hv : 0 ≤ v) (hw : w ≤ v)
    {a : A} {x : S} (ha : 0 < k.K s a) (hx : 0 < k.tick s a x) (hg : w x < v x) :
    k.loss v s < D.truthful v s - k.eval w s := by
  rw [k.difference,lt_add_iff_pos_right]
  refine sum_pos' (fun b _ => mul_nonneg (k.nn s b) (sub_nonneg.mpr
    (k.guard_bound hv hw s b))) ⟨a,mem_univ _,mul_pos ha (sub_pos.mpr ?_)⟩
  apply sum_lt_sum
  · intro y _
    exact (mul_le_mul_of_nonneg_left (hw y) (k.nonneg s a y)).trans
      (mul_le_mul_of_nonneg_right (k.guard s a y) (hv y))
  exact ⟨x,mem_univ _,(mul_lt_mul_of_pos_left hg hx).trans_le
    (mul_le_mul_of_nonneg_right (k.guard s a x) (hv x))⟩

/- Stages run with n remaining decisions (backward indexing).
The process can retain the entire past in the finite state. -/
variable (F : ℕ → Decision S A) (K : ∀ n, (F n).Alter)

def reference (v : S → ℝ) : ℕ → S → ℝ
  | 0 => v
  | n+1 => (F n).truthful (reference v n)

def attacked (v : S → ℝ) : ℕ → S → ℝ
  | 0 => v
  | n+1 => (K n).eval (attacked v n)

def changed : ℕ → S → Prop
  | 0, _ => False
  | n+1, s => ∃ a, 0 < (K n).K s a ∧
    (a ≠ (F n).choice s ∨ ∃ x, 0 < (K n).tick s a x ∧ changed n x)

omit [Fintype A] in
theorem nonneg (hv : 0 ≤ v) (n : ℕ) : 0 ≤ reference F v n := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro s
    exact sum_nonneg fun x _ => mul_nonneg ((F n).nn s _ x) (ih x)

theorem feedback (hv : 0 ≤ v) (n : ℕ)
    (h : ∀ m < n, (F m).strict (reference F v m)) :
    attacked F K v n ≤ reference F v n ∧
      ∀ s, changed F K n s → attacked F K v n s < reference F v n s := by
  induction n with
  | zero => exact ⟨le_rfl,fun _ e => False.elim e⟩
  | succ n ih =>
    obtain ⟨hi,hg⟩ := ih (fun m hm => h m (by omega))
    have hn := nonneg F hv n
    have hr := h n (Nat.lt_succ_self _)
    have hh := (K n).intervention hn hi hr
    constructor
    · exact fun s => sub_nonneg.mp ((hh s).1.trans (hh s).2)
    intro s hs
    obtain ⟨a,ha,ha'|⟨x,hx,hx'⟩⟩ := hs
    · exact sub_pos.mp (((K n).immediate hr ha' ha).trans_le (hh s).2)
    exact sub_pos.mp ((hh s).1.trans_lt ((K n).later hn hi ha hx (hg x hx')))

end Decision
end RenewableSelfRevision.Hardware
