import RenewableSelfRevision.Ensemble.Components

open Real Set Matrix Finset
open RenewableSelfRevision.Sparse RenewableSelfRevision.Perron RenewableSelfRevision.Sensitivity
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] {b u q l D : ℝ} (T : Machine S b u q l D)

def recollect : Formation.Supply where
  b := b
  v := T.root
  u := u
  q := Supply.demand b u T.root
  hb := T.hb
  hv := T.hl.trans_le T.rates.1
  hu := T.hu.1
  hu1 := T.hu.2
  hq := T.inlet.demand.1
  hq1 := T.inlet.demand.2

variable [Nonempty S] (o : S) (hi : ∀ i j, reach T.K i j)

theorem measured :
    let P := T.tagged hi
    let s := T.recollect
    (∀ i a y, (s.raw P).p i (true,y,a) = u*(if y then s.q else 1-s.q)*P.p i a ∧
      (s.raw P).p i (false,y,a) = (1-u)*b*(if y then s.q else 1-s.q)*P.eigen.q i a) ∧
    s.rate P.eigen.law o eventCode false = s.d * mean eventCode o P.eigen.law ∧
    s.rate P.eigen.law o eventCode true = s.d^2 * mean eventCode o P.eigen.law ∧
    s.amount P.eigen.law o eventCode true < s.amount P.eigen.law o eventCode false ∧
    ∀ (i : S) (reserve : ℝ), reserve ∈ Set.Icc (0:ℝ) 1 →
      ∀ fresh free two : Bool, Soft.costLimit
        (s.observed P o eventCode i reserve fresh free (Formation.Supply.width two)) (log s.R)
        (s.amount P.eigen.law o eventCode fresh) := by
  obtain ⟨j,hj⟩ := T.edge_mark o
  exact T.recollect.two_counts (T.tagged hi) o eventCode (T.agreement hi) rfl
    (fun _ a => by unfold eventCode;split <;> simp) ⟨o,(true,j),hj,rfl⟩

end RenewableSelfRevision.Ensemble.Machine
