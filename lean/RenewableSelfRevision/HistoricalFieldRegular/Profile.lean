import RenewableSelfRevision.HistoricalFieldRegular.Spatial
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [TopologicalSpace X] {f g : Form X ι}

variable [DecidableEq ι] {i : ι} {u v : Form X ι}

def signal (a : X → ℝ) (b : X → ι → ℝ) (p : X × (ι → ℝ)) :=
  a p.1 + ∑ j, b p.1 j * p.2 j

omit [TopologicalSpace X] in
theorem signal_deriv (a : X → ℝ) (b : X → ι → ℝ) (i : ι) :
    D i (signal a b) (fun p => b p.1 i) := by
  intro x y s
  have eq (u : ℝ) : signal a b (x,PDE.shift i u y) =
      signal a b (x,y) + b x i * u := by
    simp [signal,PDE.shift,mul_add,Finset.sum_add_distrib,Pi.single_apply,add_assoc]
  simp only [eq]
  simpa using (((hasDerivAt_id' s).const_mul (b x i)).const_add (signal a b (x,y)))

theorem profile {k : ℝ} (hk : 0 < k) {a : X → ℝ} {b : X → ι → ℝ}
    (ha : Continuous a) (hb : Continuous b) {B : ℝ} (hB : ∀ x j, |b x j| ≤ B)
    (i : ι) : Smooth Bdd i (fun z => HistoricalDynamics.Fields.ligand k (signal a b z)) := by
  refine logistic hk ?_ (signal_deriv a b i) ⟨by fun_prop,B,fun z => hB _ i⟩
    (D.const (fun x => b x i))
  unfold signal
  fun_prop

omit [Fintype ι] in
theorem finite_sum {J : Type*} (s : Finset J) (F : J → Form X ι)
    (h : ∀ j, Smooth Bdd i (F j)) : Smooth Bdd i (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Smooth.const 0
  | @insert j s hj ih => rw [Finset.sum_insert hj];exact (h j).add ih

omit [Fintype ι] in
theorem finite_prod {J : Type*} (s : Finset J) (F : J → Form X ι)
    (h : ∀ j, Smooth Bdd i (F j)) : Smooth Bdd i (∏ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Smooth.const 1
  | @insert j s hj ih => rw [Finset.prod_insert hj];exact (h j).mul ih

end RenewableSelfRevision.HistoricalFieldRegular
