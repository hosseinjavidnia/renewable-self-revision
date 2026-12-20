import RenewableSelfRevision.Entry.Fixed
import RenewableSelfRevision.Routed.Law

/-! Paid entry and terminal tests for the actual routed vector mark.
The lower observations may be stricter than those used in the upper bound. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Upper Markov Markov.Law Routed Transport Joint Coefficient
open scoped Topology Classical
variable {S A V m : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)
    (R : Routes (Routed.law M J t) V) (o : S)
    (check : Observations R o) (test : ℝ → Set (State R o))
    (check' : Observations R o) (test' : ℝ → Set (State R o))
    (D : Set (State R o)) {γ : ℝ} {e e' : ℝ → ℝ}
    (I : Installation (R.Lift o) A) (bill : ℝ → Vec m)

def excess (i : R.Lift o) (w : List A) :=
  (Routed.law M J t).accumulated J (R.mode o i) w - w.length • current M J t o

def score (i : R.Lift o) (w : List A) := currentSize (excess M J t R o i w)

def combined (B : ℝ) (w : List A) :=
  currentSize (excess M J t R o (I.start B) w + bill B)

theorem routed_entry (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0)
    (hg : Geometry D γ) (ht : Approximation R o test D e) (ht' : Approximation R o test' D e')
    (hend : I.success (service R o check test) (score M J t R o)
      (physical M (R.mode o)) (service R o check' test')) :
    Estimates ((I.trial (service R o check test) (combined M J t R o I bill)).result
      (physical M (R.mode o))) (basePrice M J t (current M J t o)) (-coefficient M J t R o D) := by
  have hu := finite_comparison M J t R o check test D hcut hmean hg ht
  have hl := finite_comparison M J t R o check' test' D hcut hmean hg ht'
  apply I.fixed_estimates _ (score M J t R o) _ _ _ hu.nn hu.upper hl.lower _ hend
  refine Eventually.of_forall (fun B => ⟨currentSize (bill B),fun w => ?_⟩)
  rw [combined,score,currentSize,currentSize,currentSize,map_add]
  exact norm_correction _ _

end RenewableSelfRevision.Entry
