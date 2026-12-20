import RenewableSelfRevision.Spill.Records
noncomputable section
namespace RenewableSelfRevision.Spill.Physical
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve Routed
open scoped Classical
variable {S A V m : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)
    (R : Routes (law M J t) V) (o : S)
    (check : Observations R o) (test : ℝ → Set (State R o)) (D : Set (State R o))
    {γ : ℝ} {e : ℝ → ℝ}
    (hcut : R.Cut) (hmean : ∀ l, Routed.load R o l ≤ 0)
    (hg : Geometry D γ) (ht : Approximation R o test D e)

def rejected (hg : Geometry D γ) :=
  expectedLoss (R.lifted o) (R.start o) (obs M J t R o) (resource m) hg
def shift (hg : Geometry D γ) :=
  target (R.lifted o) (R.start o) (obs M J t R o) (resource m) (signal (CriticalLine R o) m) hg

def outlier (hg : Geometry D γ) (δ B : ℝ) (i : R.Lift o) (w : List A) :=
  δ ≤ ‖deviation M J t R o B i w + shift M J t R o D hg‖ ∨
    ∃ j, δ ≤ |scaled (R.lifted o) (critical R o) j B i w - rejected M J t R o D hg j|

include hcut hmean hg ht in
theorem physical_rare {δ : ℝ} (hδ : 0 < δ) :
    rare (R.lifted o) (service R o check test) (outlier M J t R o D hg δ) := by
  refine converted (R.lifted o) (R.start o) (obs M J t R o) (service R o check test)
    (surplus R o) (critical R o) (resource m) (obs_center M J t R o)
    (surplus_mean R o) (fun _ _ _ => rfl) hg (bracket R o check test D hcut hmean ht)
    (signal (CriticalLine R o) m) (deviation M J t R o) ?_ hδ
  intro B i w ha
  rw [centeredMark,actual_mark M J t R o i w ha,deviation]

include hcut hmean hg ht in
theorem physical_records {δ : ℝ} (hδ : 0 < δ) :
    let q := (R.lifted o).weightPath
    let pass := service R o check test
    let miss := outlier M J t R o D hg δ
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i,
      0 < Upper.mass q i (pass B i) n ∧
      Upper.mass q i (fun w => pass B i w ∧ miss B i w) n /
        Upper.mass q i (pass B i) n ≤ Real.exp (-(k*n/B^2)) :=
  conditional (R.lifted o) (service R o check test) (F:=outlier M J t R o D hg δ)
    (physical_rare M J t R o check test D hcut hmean hg ht hδ)

include hg in
theorem physical_zero :
    0 ≤ coefficient M J t R o D - reference M J t R o D ∧
    (coefficient M J t R o D = reference M J t R o D ↔ shift M J t R o D hg = 0) := by
  exact difference (R.lifted o) (R.start o) (obs M J t R o) (resource m) hg
    (signal (CriticalLine R o) m)

end RenewableSelfRevision.Spill.Physical
