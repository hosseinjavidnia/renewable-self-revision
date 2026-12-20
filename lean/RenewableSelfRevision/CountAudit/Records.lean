import RenewableSelfRevision.CountAudit.Accessible

/-! The silence experiment starts with the actual mass remaining after
n successful periods. No conditioning on subsequent survival is allowed. -/
noncomputable section
namespace RenewableSelfRevision.Counting.Changes
open Renewal Matrix Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype S] {M N : Matrix S S ℝ} {μ : Measure Ω} {u : S → ℝ}
  {X : ℕ → Ω → S} {k l : Kernel S S} {F J : ℕ → Set Ω}

def silence (F J : ℕ → Set Ω) (n m : ℕ) :=
  {ω | ω ∈ F n → ω ∈ F (n+m) ∧ ω ∈ quiet J n m}

def waiting (F J : ℕ → Set Ω) (n : ℕ) :=
  (⋂ t, F t) ∩ {ω | ∃ j, ω ∈ J (n+j)}

omit [MeasurableSpace Ω] in
theorem wait_anti (F J : ℕ → Set Ω) : Antitone (waiting F J) := by
  apply antitone_nat_of_succ_le
  rintro n ω ⟨h, j,hj⟩
  exact ⟨h,j+1,by rwa [show n+(j+1) = n+1+j by omega]⟩

omit [MeasurableSpace Ω] in
theorem wait_eq (F : ℕ → Set Ω) (J : ℕ → Set Ω) (n : ℕ) :
    waiting F J n = (⋂ t, F t) \ ((⋂ m, silence F J n m) ∩ F n) := by
  ext ω
  constructor
  · rintro ⟨hw,j,hj⟩
    refine ⟨hw,?_⟩
    rintro ⟨hp,hn⟩
    exact (mem_iInter.mp hp (j+1) hn).2 j (Nat.lt_succ_self j) hj
  rintro ⟨hw,hh⟩
  refine ⟨hw,?_⟩
  by_contra hb
  exact hh ⟨mem_iInter.mpr (fun m _ => ⟨mem_iInter.mp hw _,fun j _ hj => hb ⟨j,hj⟩⟩),
    mem_iInter.mp hw _⟩

omit [MeasurableSpace Ω] in
theorem included (h : Antitone F) (J : ℕ → Set Ω) (n : ℕ) :
    (⋂ m, silence F J n m) ∩ F n ⊆ ⋂ t, F t := by
  rintro ω ⟨hw,hn⟩
  exact mem_iInter.mpr fun t => h (Nat.le_add_left t n) ((mem_iInter.mp hw t hn).1)

structure Marks (μ : Measure Ω) (X : ℕ → Ω → S) (F J : ℕ → Set Ω)
    (k l : Kernel S S) (M N : Matrix S S ℝ) (u : S → ℝ) : Prop where
  all : Observed μ X F k M u
  nn : ∀ i j, 0 ≤ N i j
  le : ∀ i j, N i j ≤ M i j
  atom : ∀ i j, l i {j} = ENNReal.ofReal (N i j)
  start : ∀ n : ℕ, Restart (μ.restrict (F n)) (fun _ => l)
    (fun j => X (n+j)) (silence F J n)

namespace Marks
variable (h : Marks μ X F J k l M N u)
include h

omit [MeasurableSingletonClass S] in
theorem split : Split M N := ⟨h.nn,h.le,h.all.cap⟩

theorem silent (n : ℕ) : Observed (μ.restrict (F n)) (fun j => X (n+j))
    (silence F J n) l N (u ᵥ* M^n) := by
  refine ⟨h.start n,h.nn,h.split.small,h.atom,vec_nn M u h.all.nn h.all.pos n,?_⟩
  intro i
  have he := atom_step h.all.nn h.all.pos h.all.atom h.all.init n i
  rw [← h.all.start.endpoints] at he
  exact he

omit [MeasurableSingletonClass S] in
theorem measured (n : ℕ) : MeasurableSet (waiting F J n) := by
  rw [wait_eq F]
  exact (MeasurableSet.iInter h.all.start.active).diff
    ((MeasurableSet.iInter (h.start n).active).inter (h.all.start.active n))

variable [IsFiniteMeasure μ]

theorem silent_mass (n : ℕ) :
    μ.real ((⋂ m, silence F J n m) ∩ F n) =
      ∑ i, u i * (M^n *ᵥ survival N) i := by
  rw [measureReal_def,← Measure.restrict_apply' (h.all.start.active n),
    (h.silent n).limit,ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h.silent n).pos i) (survival_nonneg h.nn h.split.small i))]
  exact (dotProduct_mulVec u (M^n) (survival N)).symm

theorem future (n : ℕ) : μ.real (waiting F J n) = ∑ i, u i * gap M N n i := by
  rw [wait_eq F,measureReal_diff (included h.all.start.next J n)
    ((MeasurableSet.iInter (h.start n).active).inter (h.all.start.active n)),h.silent_mass,
    measureReal_def,h.all.limit,ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg (h.all.pos i) (survival_nonneg h.all.nn h.all.cap i))]
  simp only [gap,mul_sub,Finset.sum_sub_distrib]

theorem probability :
    μ.real ((⋂ t, F t) ∩ {ω | ∀ n : ℕ, ∃ j, ω ∈ J (n+j)}) =
      ∑ i, u i * remaining M N i := by
  have he : ((⋂ t, F t) ∩ {ω | ∀ n : ℕ, ∃ j, ω ∈ J (n+j)}) = ⋂ n, waiting F J n := by
    ext ω
    simp [waiting,forall_and]
  rw [he]
  have hx := tendsto_measure_iInter_atTop (μ:=μ) (fun i => (h.measured i).nullMeasurableSet)
    (wait_anti F J) ⟨0,measure_ne_top μ _⟩
  have hr : Tendsto (fun n => μ.real (waiting F J n)) atTop (𝓝 (μ.real (⋂ n, waiting F J n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hx
  simp_rw [h.future] at hr
  exact tendsto_nhds_unique hr (tendsto_finset_sum _ (fun i _ =>
    (h.split.limit i).const_mul (u i)))

theorem repeated :
    (0 < μ.real ((⋂ t, F t) ∩ {ω | ∀ n : ℕ, ∃ j, ω ∈ J (n+j)})) ↔
    ∃ C : Set S, Class M C ∧ (∃ i ∈ C, reached u M i) ∧ ∃ i ∈ C, ∃ j, N i j < M i j := by
  rw [h.probability]
  exact h.split.criterion h.all.pos

end Marks
end RenewableSelfRevision.Counting.Changes
