import RenewableSelfRevision.Predictor.Grid

noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor Matrix
open scoped Classical Matrix Matrix.Norms.Operator
variable {S : Type*} [Fintype S] {F : Type*} [Field F]

structure Tape (S F : Type*) where
  power : S → F
  total : S → F
  weight : F
  spent : ℕ

/-- One matrix-vector product, scaled vector accumulation, and the next
Poisson weight. The matrix arithmetic budget includes the d² additions
of the matrix-vector recurrence, starting each row at zero. -/
def run (P : Matrix S S F) (u : F) (v : S → F) : ℕ → Tape S F
  | 0 => ⟨v,v,1,0⟩
  | n+1 =>
    let t := run P u v n
    let x := P *ᵥ t.power
    let w := t.weight * u / (n+1)
    let d := Fintype.card S
    ⟨x, t.total + w • x, w, t.spent + 2*d^2+2*d+2⟩

theorem weight_step (u : F) (n : ℕ) :
    u^n / n.factorial * u / (n+1) = u^(n+1)/(n+1).factorial := by
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem evaluate_run (P : Matrix S S F) (u : F) (v : S → F) (n : ℕ) :
    let t := run P u v n
    let d := Fintype.card S
    t.power = P^n *ᵥ v ∧ t.total = evaluate P u (n+1) *ᵥ v ∧
    t.weight = u^n / n.factorial ∧ t.spent = n * (2*d^2+2*d+2) := by
  induction n with
  | zero => simp [run,evaluate]
  | succ n ih =>
    obtain ⟨hx,hy,hw,hc⟩ := ih
    simp only [run,hx,hy,hw,hc,weight_step,evaluate,
      Finset.sum_range_succ _ (n+1), add_mulVec, smul_mulVec, mulVec_mulVec, ←pow_succ']
    simp; ring

def output (Q : Matrix S S F) (a t : F) (v : S → F) (m n : ℕ) :=
  (1-a*t/m)^m • (run (1+a⁻¹ • Q) (a*t) v n).total

theorem output_eq (Q : Matrix S S F) (a t : F) (v : S → F) (m n : ℕ) :
    output Q a t v m n = approx Q a t m (n+1) *ᵥ v := by
  rw [output,(evaluate_run ..).2.1,approx,smul_mulVec]

def slack (P : Matrix S S F) (u : F) (v : S → F) (m n : ℕ) : F :=
  let lo := (1-u/m)^m
  let hi := ((1+u/m)^m)⁻¹
  let next := (run P u v n).weight * u / (n+1)
  next / (1-u/(n+2)) + (hi-lo)/lo

theorem slack_eq (P : Matrix S S F) (u : F) (v : S → F) (m n : ℕ) :
    slack P u v m n = allowance u m (n+1) := by
  simp only [slack,(evaluate_run ..).2.2.1,weight_step,allowance,Nat.cast_succ]
  ring

/-- Entry setup for P, u, shared division u/m, plus and minus, reciprocal
for upper, next weight and tail factor, relative discrepancy and total.
Scalar dot product uses 2d operations before final scaling and two
endpoint shifts. For d outputs the d diagonal additions use the slack
from preparing off-diagonal entries by division alone. -/
def ceiling (d m n : ℕ) := 2*(n+1)*d^2 + 2*(n+1)*d + 4*n + 2*m + 20

theorem run_cost (P : Matrix S S F) (u : F) (v : S → F) (m n : ℕ) :
    let d := Fintype.card S
    (run P u v n).spent + (2*d^2) + 2*d + (2*m + 15) + 2 ≤ ceiling d m n := by
  simp only [(evaluate_run P u v n).2.2.2,ceiling]
  nlinarith

theorem vector_cost (P : Matrix S S F) (u : F) (v : S → F) (m n : ℕ) :
    let d := Fintype.card S
    (run P u v n).spent + (d^2 + d) + 3*d + (2*m + 15) ≤ ceiling d m n := by
  simp only [(evaluate_run P u v n).2.2.2,ceiling]
  have h : 2*Fintype.card S ≤ (Fintype.card S)^2+1 := by
    exact_mod_cast (show 2*(Fintype.card S:ℤ) ≤ (Fintype.card S:ℤ)^2+1 by nlinarith [sq_nonneg ((Fintype.card S:ℤ) - 1)])
  nlinarith

end RenewableSelfRevision.Admission
