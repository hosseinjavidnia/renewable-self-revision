import RenewableSelfRevision.Triangle.Fivefold

/-! A single fair packet stream, with a possible reservation m ≤ B.
Ordinary receipts can spill. The alternative intervention consumes
exactly one distinct packet at each site through the one installed port. -/
noncomputable section
namespace RenewableSelfRevision.Placement.Line
open Set Filter Real Topology
open scoped Classical

abbrev Act := Bool
abbrev State := ℕ
abbrev Word := List Act
def full : State := 0
def Valid (b s : ℕ) := s ≤ b
def alphabet := (Finset.univ : Finset Act)
def step (s : ℕ) (a : Act) := if a then s+1 else s-1
def spill (s : ℕ) (a : Act) : ℕ := if s=0 ∧ a=false then 1 else 0
def lost (s : ℕ) : Word → ℕ
  | [] => 0
  | a::w => spill s a + lost (step s a) w
def finish (s : ℕ) : Word → ℕ
  | [] => s
  | a::w => finish (step s a) w
def survives (b s : ℕ) : Word → Prop
  | [] => Valid b s
  | a::w => Valid b s ∧ survives b (step s a) w
def changes (w : Word) := w.count true
def use (w : Word) : ℤ := 2 * (changes w:ℤ) - w.length

theorem signed_balance (s : ℕ) (w : Word) :
    use w = (finish s w:ℤ) - s - lost s w := by
  induction w generalizing s with
  | nil => simp [use,changes,finish,lost]
  | cons a w ih =>
    have hh := ih (step s a)
    unfold use changes at hh ⊢
    cases a <;> cases s <;> simp [finish,lost,spill,step] at hh ⊢ <;> omega

theorem terminal_valid {b s : ℕ} {w : Word} (h : survives b s w) :
    Valid b (finish s w) := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih => exact ih h.2

theorem no_loss_window {b k : ℕ} {w : Word} (h : survives b full w)
    (hz : lost full w = 0) (hk : b ≤ k) : |use w| ≤ (k:ℤ) := by
  rw [signed_balance full,hz]
  have hi : finish full w ≤ k := (terminal_valid h : finish full w ≤ b).trans hk
  simpa [full] using hi

/-- Each paid site needs its own packet. -/
def assay (m s : ℕ) := Nonempty (Fin m ↪ Fin s)

theorem assay_iff (m s : ℕ) : assay m s ↔ m ≤ s := by
  constructor
  · rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  exact fun h => ⟨Fin.castLEEmb h⟩

def issue (B s : ℕ) (a : Act) := if a then s-1 else min B (s+1)
def paid (s : ℕ) (a : Act) := a=true → 0 < s

/-- The gate records the counterfactual assay. The update only issues
the ordinary debit or receipt. -/
def assess (B m s : ℕ) : Word → Prop
  | [] => assay m s
  | a::w => assay m s ∧ paid s a ∧ assess B m (issue B s a) w

theorem probed {B m s : ℕ} (hm : m ≤ B) (hs : s ≤ B) (w : Word) :
    assess B m s w ↔ survives (B-m) (B-s) w := by
  induction w generalizing s with
  | nil => rw [assess,survives,assay_iff,Valid]; omega
  | cons a w ih =>
    have hx : issue B s a ≤ B := by cases a <;> simp [issue]; omega
    rw [assess,assay_iff,ih hx,survives,Valid]
    by_cases h : paid s a
    · have he : B-issue B s a = step (B-s) a := by
        cases a <;> simp [issue,step,paid] at h ⊢ <;> omega
      rw [he,and_iff_right h]
      exact and_congr_left fun _ => by omega
    have hh : ¬ survives (B-m) (step (B-s) a) w := by
      intro hw
      have hh : Valid (B-m) (step (B-s) a) := by cases w <;> simp [survives] at hw <;> tauto
      cases a <;> simp [paid,Valid,step] at h hh; omega
    simp [h,hh]

def switches (r : Bool) : Word → ℕ
  | [] => 0
  | a::w =>
    let t := if a then !r else r
    (if t = r then 0 else 1) + switches t w

theorem counted (r : Bool) (w : Word) : switches r w = changes w := by
  induction w generalizing r with
  | nil => simp [switches,changes]
  | cons a w ih => cases a <;> cases r <;> simp [switches,ih,changes,add_comm]

end RenewableSelfRevision.Placement.Line
