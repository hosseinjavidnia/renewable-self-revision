import RenewableSelfRevision.Response.Differential
import RenewableSelfRevision.Predictor.ShieldGate

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]

theorem matrix_deriv {f : ℝ → Matrix S S ℝ} {M : Matrix S S ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => f s i j) (M i j) t) :
    HasDerivAt f M t := by
  let L : (S → S → ℝ) →L[ℝ] Matrix S S ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt
    (fun s i j => f s i j) (fun i j => M i j) t from
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i))

def cell (k : ℝ) : Matrix Bool Bool ℝ :=
  fun i j => if i then 0 else if j then k else -k

def propCell (k t : ℝ) : Matrix Bool Bool ℝ :=
  fun i j => if i then if j then 1 else 0
    else if j then coupon t k else exp (-(k*t))

theorem cell_deriv (k t : ℝ) (i j : Bool) :
    HasDerivAt (fun s => propCell k s i j) ((propCell k t*cell k) i j) t := by
  have hh := (((hasDerivAt_id' t).const_mul k).neg.exp)
  cases i <;> cases j <;> simp [Matrix.mul_apply,propCell,cell,coupon]
  · simpa using hh
  · simpa using hh.const_sub 1
  all_goals exact hasDerivAt_const ..

abbrev Pair := Bool × Bool

def cells (k K : ℝ) : Matrix Pair Pair ℝ :=
  fun i j => cell k i.1 j.1 * (1 : Matrix Bool Bool ℝ) i.2 j.2 +
    (1 : Matrix Bool Bool ℝ) i.1 j.1 * cell K i.2 j.2

def propPair (k K t : ℝ) : Matrix Pair Pair ℝ :=
  fun i j => propCell k t i.1 j.1 * propCell K t i.2 j.2

theorem cells_killed {k K : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K) : Killed (cells k K) := by
  constructor
  · rintro ⟨i,j⟩ ⟨l,m⟩ h
    cases i <;> cases j <;> cases l <;> cases m <;>
      simp_all [cells,cell]
  rintro ⟨i,j⟩
  cases i <;> cases j <;>
    simp [Fintype.sum_prod_type,cells,cell,Matrix.one_apply]

theorem pair_deriv (k K t : ℝ) : HasDerivAt (propPair k K) (propPair k K t*cells k K) t := by
  refine matrix_deriv fun i j => ?_
  have hh := (cell_deriv k t i.1 j.1).fun_mul (cell_deriv K t i.2 j.2)
  convert hh using 1
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,propPair,cells,Matrix.one_apply,
    mul_add,sum_add_distrib]
  simp
  ring

theorem pair_flow (k K : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    propPair k K t = flow (cells k K) t := by
  refine unique_flow ht _ ?_ (fun s _ => (pair_deriv k K s).hasDerivWithinAt)
  ext ⟨i,j⟩ ⟨l,m⟩
  cases i <;> cases j <;> cases l <;> cases m <;>
    simp [propPair,propCell,coupon]

def basePair (i : Pair) : ℝ := if i=(false,false) then 1 else 0
def readPair (i : Bool) (x : Pair) : ℝ := if (if i then x.2 else x.1) then 1 else 0

theorem pair_payoff (q : Bool → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Bool) :
    payoff basePair (flow (cells (q false) (q true)) t) (readPair i) = coupon t (q i) := by
  rw [←pair_flow _ _ ht,payoff]
  cases i <;> simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    propPair,propCell,basePair,readPair,coupon] <;> ring

end RenewableSelfRevision.Response


