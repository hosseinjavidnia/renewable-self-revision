import RenewableSelfRevision.Renewal.Funding

/-! Paid intervention experiments. Guards are required before each transaction. -/
namespace RenewableSelfRevision.Operations

open RenewableSelfRevision.Renewal

/-- All receipts can be withdrawn without affecting any full five-turn spend,
including a funded next instant, when the initial reserve dominates six debits. -/
theorem carried (capacity target price stock n : Nat)
    (small : stock ≤ capacity) (rich : target + n * price ≤ stock) :
    Feasible capacity target stock (List.replicate n ⟨price,0⟩) := by
  induction n generalizing stock with
  | zero =>
    simp only [List.replicate_zero, Feasible, Nat.zero_mul, Nat.add_zero] at *
    exact ⟨small, rich⟩
  | succ n ih =>
    rw [List.replicate_succ, Feasible]
    dsimp only
    rw [Nat.succ_mul] at rich
    exact ⟨small, by omega, ih _ (by omega) (by omega)⟩

theorem nominal_carried (K p : Nat) (k : 0 < K) (hp : p ≤ K) :
    Feasible (1000*K-2) (2*K+p) (1000*K-2) (List.replicate 5 ⟨2*K+p,0⟩) := by
  apply carried <;> omega

/-- A one-debit stock ensures immediate payment on every offered path.
The same period with a one-debit terminal test succeeds exactly on covers. -/
theorem one_debit (capacity price receipt : Nat) (h : price ≤ capacity) :
    Feasible capacity 0 price [⟨price,receipt⟩] ∧
    (Feasible capacity price price [⟨price,receipt⟩] ↔ price ≤ receipt) := by
  simp only [Feasible]
  omega

/-- Complete fixed-price terminal paths need a receipt even at the last observation. -/
theorem one_debit_history (capacity price : Nat) (h : price ≤ capacity)
    (r : List Nat) (cap : ∀ a ∈ r, a ≤ price) :
    Feasible capacity price price (r.map (fun x => ⟨price,x⟩)) ↔ ∀ a ∈ r, a = price := by
  induction r with
  | nil => simp [Feasible,h]
  | cons a r ih =>
    have u := cap a (by simp)
    have v : ∀ b ∈ r, b ≤ price := fun b hb => cap b (by simp [hb])
    have w := ih v
    rw [List.map_cons, Feasible]
    have hm : min capacity (price-price+a) = a := by omega
    rw [hm]
    constructor
    · rintro ⟨-, -, z⟩
      have l : price ≤ a := by
        cases r with
        | nil => exact z.2
        | cons b r => exact z.2.1
      have eq : a = price := by omega
      rw [eq] at z
      simp only [List.forall_mem_cons]
      exact ⟨eq,w.mp z⟩
    · intro z
      simp only [List.forall_mem_cons] at z
      rw [z.1]
      exact ⟨h, Nat.le_refl _, w.mpr z.2⟩

/-- A failed attempt can wash a prep, losing the original support. A later
repair of one link cannot either leave two or erase its actual input. -/
theorem links (L copied renewed : Nat) (a : copied ≤ L) (u : renewed ≤ 2) :
    (copied+2 ≤ L+2 ∧ 2+copied+renewed = copied+2+renewed) ∧
    (renewed = 1 → 0 < renewed ∧ renewed < 2) ∧
    (renewed < 2 → ¬ 2 ≤ renewed) ∧
    (2 ≤ renewed ↔ renewed = 2) := by omega

/-- After a retained rear candidate, total consumption and washing determine the
terminal support count whether the moving word replaced the old one or was washed. -/
theorem identify_links {L inFlow washed retired held links m : Nat}
    (balance : L + 2 + inFlow = L + links + washed + retired + held)
    (known : inFlow = m + L) (waste : washed+retired+held=L+2) :
    links=m := by omega

/-- The exchange pair keeps distinct willingness-to-pay constraints. -/
def payable (r h l : Nat) (deliver : Bool) : Prop :=
  if deliver then 2*r ≤ h ∧ r ≤ h-2*r ∧ r ≤ l+r else r ≤ h ∧ r ≤ l

theorem exchange (K p : Nat) (hp : p ≤ K) (b : Bool) :
    let B := 2*K+2
    let r := B+1
    (payable r (3*r+B-p) 0 b ↔ b = true) ∧
    (payable r (2*r+B-p) r b ↔ b = false) ∧
    (3*r+B-p-2*r-r)+(0+r-r)=B-p ∧
    (2*r+B-p-r)+(r-r)=r+B-p := by
  dsimp only
  cases b <;> simp [payable] <;> omega

/-- A different-tip reversal that matches after service has necessarily moved
the tested line if a keep has no other means of changing the tip. -/
theorem must_move (old input finalTip : Bool) (different : old ≠ input)
    (moved : Prop) (conserved : ¬ moved → finalTip = old)
    (matched : finalTip = input) : moved := by
  apply Classical.byContradiction
  intro hn
  exact different ((conserved hn).symm.trans matched)

end RenewableSelfRevision.Operations

