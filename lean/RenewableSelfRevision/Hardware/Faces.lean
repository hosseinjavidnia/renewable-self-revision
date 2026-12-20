import RenewableSelfRevision.Hardware.Counter

namespace RenewableSelfRevision.Hardware.Faces

-- Thresholds are odd halves. Double the input before comparing.
def signal (x : Bool) : ℤ := if x then 1 else 0
def atHalf (w : ℤ) := decide (1 < 2*w)
def atThree (w : ℤ) := decide (3 < 2*w)
def wire (x : Bool) := atHalf (signal x)
def inv (x : Bool) := atHalf (1 - signal x)
def gate (x y : Bool) := atThree (signal x + signal y)
def fork (x : Bool) := (wire x, wire x)
def either (x y : Bool) := inv (gate (inv x) (inv y))
def mux (e x s : Bool) := either (gate e x) (gate (inv e) s)

@[simp] theorem wire_eq (x : Bool) : wire x = x := by cases x <;> decide
@[simp] theorem inv_eq (x : Bool) : inv x = !x := by cases x <;> decide
@[simp] theorem gate_eq (x y : Bool) : gate x y = (x && y) := by cases x <;> cases y <;> decide
@[simp] theorem fork_eq (x : Bool) : fork x = (x,x) := by simp [fork]
@[simp] theorem either_eq (x y : Bool) : either x y = (x || y) := by cases x <;> cases y <;> decide
@[simp] theorem mux_eq (e x s : Bool) : mux e x s = if e then x else s := by
  cases e <;> cases x <;> cases s <;> decide

/-- Combined signed-input and threshold error below one half unit is safe.
Here e is deviation on the doubled scale. -/
theorem robust (w : ℤ) {e : ℝ} (he : |e| < 1) :
    (atHalf w = true ↔ 1 < 2*(w:ℝ)+e) ∧ (atThree w = true ↔ 3 < 2*(w:ℝ)+e) := by
  rw [abs_lt] at he
  simp only [atHalf,atThree,decide_eq_true_eq]
  constructor
  · by_cases hw : 1 < 2*w
    · have h : (2:ℝ) ≤ 2*w := by exact_mod_cast (show 2 ≤ 2*w by omega)
      exact iff_of_true hw (by linarith)
    have h : (2:ℝ)*w ≤ 0 := by exact_mod_cast (show 2*w ≤ 0 by omega)
    exact iff_of_false hw (by linarith)
  by_cases hw : 3 < 2*w
  · have h : (4:ℝ) ≤ 2*w := by exact_mod_cast (show 4 ≤ 2*w by omega)
    exact iff_of_true hw (by linarith)
  have h : (2:ℝ)*w ≤ 2 := by exact_mod_cast (show 2*w ≤ 2 by omega)
  exact iff_of_false hw (by linarith)

def column (mode axial data : Bool) :=
  atHalf (signal axial + signal (gate mode data) - signal (gate mode (inv data)))

theorem drive (axial data : Bool) :
    column true axial data = data ∧ column false axial data = axial := by
  cases axial <;> cases data <;> decide

def nand (x y : Bool) := inv (gate x y)

def diamond (x y : Bool) :=
  let h := nand x y
  let p := nand x (fork h).1
  let q := nand y (fork h).2
  nand p q

def exchange (x y : Bool) :=
  let u := fork (diamond (fork x).1 (fork y).1)
  (diamond u.1 (fork x).2, diamond u.2 (fork y).2)

@[simp] theorem crossing (x y : Bool) : exchange x y = (y,x) := by
  cases x <;> cases y <;> decide

def shared (phase x y : Bool) := either (gate phase x) (gate (inv phase) y)

theorem alternate (x y : Bool) :
    shared true x y = x ∧ shared false x y = y := by
  cases x <;> cases y <;> decide

/-- Without inhibition any sequence of increasing updates started in
the same initial state maintains the input order. -/
def follow {S I : Type*} (step : S → I → S) (x : I) (s : S) : ℕ → S
  | 0 => s
  | n+1 => step (follow step x s n) x

theorem monotone {S I : Type*} [Preorder S] [Preorder I] (step : S → I → S)
    (h : ∀ s t x y, s ≤ t → x ≤ y → step s x ≤ step t y) (s : S) (n : ℕ) :
    Monotone (fun x => follow step x s n) := by
  intro x y he
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact h _ _ _ _ ih he

theorem impossible {S : Type*} [Preorder S] (step : S → Bool → S)
    (h : ∀ s t x y, s ≤ t → x ≤ y → step s x ≤ step t y)
    (out : S → Bool) (ho : Monotone out) (s : S) (n : ℕ) :
    ¬∀ x, out (follow step x s n) = !x := by
  intro hi
  have hh : out (follow step false s n) ≤ out (follow step true s n) :=
    ho (monotone step h s n (show false ≤ true by decide))
  rw [hi,hi] at hh
  contradiction

end RenewableSelfRevision.Hardware.Faces
