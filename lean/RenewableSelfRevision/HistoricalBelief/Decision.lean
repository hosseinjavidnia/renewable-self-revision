import RenewableSelfRevision.HistoricalBasal.Kernel
import RenewableSelfRevision.HistoricalDynamics.Selection

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open Filter Topology Finset
open scoped Classical

structure Process (X A O : Type*) [MeasurableSpace X] [Fintype O] where
  p : X → A → O → ℝ
  next : X → A → O → X
  nonneg : ∀ x a o,0 ≤ p x a o
  total : ∀ x a,∑ o,p x a o ≤ 1
  prob : ∀ a o,Measurable (fun x => p x a o)
  update : ∀ a o, Measurable (fun x => next x a o)

namespace Process
variable {X A O : Type*} [MeasurableSpace X] [Fintype O] (D : Process X A O)

def row (v : X → ℝ) (a : A) (x : X) := ∑ o,D.p x a o * v (D.next x a o)

theorem mono {u v : X → ℝ} (h : ∀ x,u x ≤ v x) (a : A) (x : X) :
    D.row u a x ≤ D.row v a x :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (D.nonneg _ _ _)

theorem measurable {v : X → ℝ} (h : Measurable v) (a : A) : Measurable (D.row v a) :=
  Finset.measurable_sum _ fun o _ => (D.prob a o).mul (h.comp (D.update a o))

theorem rows {f : ℕ → X → ℝ} {g : X → ℝ} (a : A) (x : X)
    (h : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    Tendsto (fun n => D.row (f n) a x) atTop (𝓝 (D.row g a x)) :=
  tendsto_finset_sum _ (fun _ _ => (h _).const_mul _)

variable [Fintype A] [Nonempty A]

def best (v : X → ℝ) := Finset.univ.sup' univ_nonempty (D.row v)

theorem max_eq (v : X → ℝ) (x : X) : ∃ a,D.best v x = D.row v a x := by
  obtain ⟨a,_,h⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun a => D.row v a x)
  exact ⟨a,by rw [best,Finset.sup'_apply]; exact h⟩

theorem upper (v : X → ℝ) (x : X) (a : A) : D.row v a x ≤ D.best v x :=
  (show D.row v a ≤ D.best v from Finset.le_sup' (D.row v) (mem_univ a)) x

theorem order {u v : X → ℝ} (h : ∀ x,u x ≤ v x) (x : X) : D.best u x ≤ D.best v x := by
  obtain ⟨a,ha⟩ := D.max_eq u x
  rw [ha]
  exact (D.mono h a x).trans (D.upper _ _ _)

theorem known {v : X → ℝ} (h : Measurable v) : Measurable (D.best v) :=
  Finset.measurable_sup' univ_nonempty (fun a _ => D.measurable h a)

theorem select [MeasurableSpace A] {v : X → ℝ} (h : Measurable v) :
    ∃ π : X → A,Measurable π ∧ ∀ x,D.best v x = D.row v (π x) x := by
  obtain ⟨f,hf⟩ := exists_surjective_nat A
  let ok := fun x n => D.best v x = D.row v (f n) x
  have he (x : X) : ∃ n, ok x n := by
    obtain ⟨a,ha⟩ := D.max_eq v x
    obtain ⟨n,rfl⟩ := hf a
    exact ⟨n,ha⟩
  have hm (n : ℕ) : MeasurableSet {x | ok x n} :=
    measurableSet_eq_fun (D.known h) (D.measurable h (f n))
  exact ⟨fun x => f (Nat.find (he x)),(measurable_of_countable f).comp
    (measurable_find he hm),fun x => Nat.find_spec (he x)⟩

def V : ℕ → X → ℝ
  | 0 => fun _ => 1
  | n+1 => D.best (V n)

def value (x : X) := ⨅ n,D.V n x

theorem bV (n : ℕ) : Measurable (D.V n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact D.known ih

theorem bValue : Measurable D.value := Measurable.iInf D.bV

theorem lower (n : ℕ) (x : X) : 0 ≤ D.V n x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [V]
    obtain ⟨a,ha⟩ := D.max_eq (D.V n) x
    rw [ha]
    exact sum_nonneg fun o _ => mul_nonneg (D.nonneg _ _ _) (ih _)

theorem down (x : X) : Antitone (fun n => D.V n x) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing x with
  | zero =>
    change D.best (D.V 0) x ≤ 1
    obtain ⟨a,ha⟩ := D.max_eq (D.V 0) x
    rw [ha]
    simpa [row,V] using D.total x a
  | succ n ih => exact D.order ih x

theorem convergence (x : X) :
    Tendsto (fun n => D.V n x) atTop (𝓝 (D.value x)) :=
  tendsto_atTop_ciInf (D.down x) ⟨0,by rintro _ ⟨n,rfl⟩;exact D.lower n x⟩

theorem range (x : X) : 0 ≤ D.value x ∧ D.value x ≤ 1 :=
  ⟨ge_of_tendsto (D.convergence x) (Eventually.of_forall fun n => D.lower n x),
    le_of_tendsto (D.convergence x) (Eventually.of_forall fun n => D.down x (Nat.zero_le n))⟩

theorem fixed (x : X) : D.value x = D.best D.value x := by
  have h := (D.convergence x).comp (tendsto_add_atTop_nat 1)
  apply le_antisymm
  · by_contra! h'
    obtain ⟨c,hc,hu⟩ := exists_between h'
    have hm : ∀ᶠ n in atTop,∀ a,D.row (D.V n) a x < c := by
      exact eventually_all.mpr fun a => (D.rows a x (f:=D.V) D.convergence).eventually
        (gt_mem_nhds ((D.upper _ _ _).trans_lt hc))
    obtain ⟨n,hn,hh⟩ := (hm.and (h.eventually (lt_mem_nhds hu))).exists
    obtain ⟨a,ha⟩ := D.max_eq (D.V n) x
    exact (hn a).not_ge (hh.le.trans_eq ha)
  obtain ⟨a,ha⟩ := D.max_eq D.value x
  rw [ha]
  exact le_of_tendsto_of_tendsto (D.rows a x (f:=D.V) D.convergence) h
    (Eventually.of_forall fun n => D.upper _ _ a)

theorem greatest (u : X → ℝ) (h : ∀ x,u x ≤ D.best u x) (hu : ∀ x,u x ≤ 1)
    (x : X) : u x ≤ D.value x := by
  apply ge_of_tendsto (D.convergence x)
  apply Eventually.of_forall
  intro n
  induction n generalizing x with
  | zero => exact hu _
  | succ n ih => exact (h x).trans (D.order ih x)

end Process
end RenewableSelfRevision.HistoricalBelief
