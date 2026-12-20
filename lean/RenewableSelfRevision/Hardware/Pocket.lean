import RenewableSelfRevision.Hardware.Pawl
import RenewableSelfRevision.Supply.One

open Set Real Filter Topology Matrix RenewableSelfRevision.Supply
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

/-- Pre-service arrest and retention. Unseated pellets can never be compressed.
The refill bit is only used on a service branch. -/
def draw (full arrested : Bool) := full && arrested
def next (full arrested refill : Bool) := (full && !arrested) || refill

def flow (b u v q : ℝ) (i : Bool) (world : Bool → ℝ) :=
  ∑ arrest : Bool, bern u arrest * (if draw i arrest then v else b) *
    ∑ refill : Bool, bern q refill * world (next i arrest refill)

def runs (b u v q : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => flow b u v q i (runs b u v q n)

theorem flow_eq (b u v q : ℝ) (f : Bool → ℝ) :
    (fun i => flow b u v q i f) = one b u v q *ᵥ f := by
  ext i
  cases i <;> simp [flow,bern,next,draw,Supply.one,mulVec,dotProduct] <;> ring

theorem runs_eq (b u v q : ℝ) (n : ℕ) :
    runs b u v q n = one b u v q ^ n *ᵥ 1 := by
  induction n with
  | zero => simp [runs];rfl
  | succ n ih =>
    rw [runs,flow_eq,ih,pow_succ',mulVec_mulVec]

theorem fixed_blind (b u q : ℝ) (n : ℕ) (i : Bool) : runs b u b q n i = b^n := by
  induction n generalizing i with
  | zero => simp [runs]
  | succ n ih =>
    rw [runs,pow_succ]
    simp [flow,bern,ih];ring

def startup (γ : ℝ) (f : Bool → ℝ) := ∑ x, bern γ x * f x

def mixture (H a d γ b u v w q : ℝ) (n : ℕ) :=
  H*(a*startup γ (runs b u v q n)+d*startup γ (runs b u w q n))

/-- The wet event is observed once per installation. The direct comparator
can keep all pellets since its value is independent of every pocket. -/
theorem wet_average (H a d γ b u v w q : ℝ) (n : ℕ) :
    mixture H a d γ b u v w q n =
      H*(a*startup γ (one b u v q^n *ᵥ 1)+d*startup γ (one b u w q^n *ᵥ 1)) ∧
    mixture H a d γ b u b b q n = H*(a+d)*b^n ∧
    mixture H a d γ b u v w q 1-mixture H a d γ b u b b q 1 =
      H*u*γ*(a*(v-b)+d*(w-b)) := by
  refine ⟨by rw [mixture,runs_eq,runs_eq],?_,?_⟩
  · simp [mixture,startup,fixed_blind,bern];ring
  simp [mixture,startup,runs_eq,one_rows,bern,unrestricted];ring

/-- Independent permanent losses pay a ring-by-ring survival tax along
the surviving good branch, with all broken histories kept outside. -/
def intact (χ b u v q : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => χ*flow b u v q i (intact χ b u v q n)

theorem retaining (χ b u v q : ℝ) (n : ℕ) (i : Bool) :
    intact χ b u v q n i = χ^n * runs b u v q n i := by
  induction n generalizing i with
  | zero => simp [intact,runs]
  | succ n ih =>
    rw [intact,runs,pow_succ]
    cases i <;> simp [flow,draw,ih] <;> ring

end RenewableSelfRevision.Hardware.Bearing
