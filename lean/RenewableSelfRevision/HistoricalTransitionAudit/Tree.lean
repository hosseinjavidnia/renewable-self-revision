import RenewableSelfRevision.HistoricalTransitionAudit.Line
import RenewableSelfRevision.HistoricalTransitionAudit.Regime
import RenewableSelfRevision.HistoricalDynamics.Alternating

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Tree
open Real MeasureTheory ProbabilityTheory Finset Filter HistoricalDynamics.Descendants
open scoped ENNReal Topology

variable {Ω V S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def living (R : Ω → V → V → Prop) (x : V) (n : ℕ) :=
  {ω | Line.generation (R ω) n x}

def continued (R : Ω → V → V → Prop) (x : V) :=
  {ω | ∃ z : ℕ → V, z 0=x ∧ ∀ n,R ω (z n) (z (n+1))}

theorem eventual (R : Ω → V → V → Prop) (x : V)
    (h : ∀ ω y, {z | R ω y z}.Finite) (hm : ∀ n,MeasurableSet (living R x n))
    {l : ℝ} (hl : Tendsto (fun n => μ.real (living R x n)) atTop (𝓝 l)) :
    MeasurableSet (continued R x) ∧ μ.real (continued R x) = l := by
  have he : continued R x = ⋂ n,living R x n := by
    ext ω
    rw [Set.mem_iInter]
    exact (Line.ray (R ω) (h ω) x).symm
  rw [he]
  refine ⟨MeasurableSet.iInter hm,?_⟩
  have hh : Antitone (living R x) :=
    fun _ _ hle _ hw => Line.earlier _ hw hle
  have hn := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (μ:=μ) (fun n => (hm n).nullMeasurableSet)
      hh ⟨0,measure_ne_top _ _⟩)
  exact tendsto_nhds_unique hn hl

variable [Fintype S]

def test (s : S → ℝ) (N : S → ℕ) := ∏ j, (1-s j) ^ N j

def pgf (μ : Measure Ω) (N : ℕ → Ω → S → ℕ) (n : ℕ) (s : S → ℝ) :=
  ∫ ω, test s (N n ω) ∂μ

theorem extinctAt (R : Ω → V → V → Prop) (x : V)
    (hm : ∀ n,MeasurableSet (living R x n)) (N : ℕ → Ω → S → ℕ)
    (he : ∀ n ω,ω ∈ living R x n ↔ ∃ j,N n ω j≠0) (n : ℕ) :
    pgf μ N n 1 = μ.real Set.univ - μ.real (living R x n) := by
  classical
  have hh : (fun ω => test (1:S → ℝ) (N n ω)) =
      (living R x n)ᶜ.indicator 1 := by
    ext ω
    by_cases h : ω ∈ living R x n
    · obtain ⟨j,hj⟩ := (he n ω).mp h
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]
      exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
    have hn (j : S) : N n ω j=0 :=
      by_contra fun hj => h ((he _ _).mpr ⟨j,hj⟩)
    simp [test,hn,h]
  unfold pgf
  rw [hh,integral_indicator_one (hm n).compl,measureReal_compl (hm n)]

def OneStep (μ : Measure Ω) (N : ℕ → Ω → S → ℕ) (K : Matrix S S ℝ) :=
  ∀ n s, (∀ j,0≤s j ∧ s j≤1) → pgf μ N (n+1) s = pgf μ N n (step K s)

theorem finite [DecidableEq S] (R : Ω → V → V → Prop) (x : V)
    (hm : ∀ n,MeasurableSet (living R x n)) (N : ℕ → Ω → S → ℕ)
    (he : ∀ n ω,ω ∈ living R x n ↔ ∃ j,N n ω j≠0)
    {K : Matrix S S ℝ} (hk : Sparse.NN K) (hp : OneStep μ N K)
    (i : S) (hi : ∀ ω j, N 0 ω j=if i=j then 1 else 0) (n : ℕ) :
    μ.real (living R x n) = μ.real Set.univ * generation K n i := by
  have ht (r s : ℕ) :
      pgf μ N r (generation K s) =
        μ.real Set.univ * (1-generation K (r+s) i) := by
    induction r generalizing s with
    | zero =>
      have hw (ω : Ω) : test (generation K s) (N 0 ω)=1-generation K s i := by
        unfold test
        rw [Finset.prod_eq_single i]
        · simp [hi]
        · exact fun j _ h => by simp [hi,Ne.symm h]
        simp
      simp [pgf,hw,smul_eq_mul]
    | succ r ih =>
      rw [hp r _ (fun j => ⟨positive hk s j,anti hk j (Nat.zero_le s)⟩)]
      rw [show r+1+s=r+(s+1) by omega]
      exact ih (s+1)
  have hy := ht n 0
  rw [Nat.add_zero, generation,show (fun _ : S => (1:ℝ))=1 from rfl,extinctAt R x hm N he] at hy
  linarith

theorem infinite [DecidableEq S] (R : Ω → V → V → Prop) (x : V)
    (h : ∀ ω y, {z | R ω y z}.Finite) (hm : ∀ n,MeasurableSet (living R x n))
    (N : ℕ → Ω → S → ℕ) (he : ∀ n ω,ω ∈ living R x n ↔ ∃ j,N n ω j≠0)
    {K : Matrix S S ℝ} (hk : Sparse.NN K) (hp : OneStep μ N K)
    (i : S) (hi : ∀ ω j, N 0 ω j=if i=j then 1 else 0) :
    μ.real (continued R x)=μ.real Set.univ * survival K i :=
  (eventual R x h hm ((limit hk i).const_mul _ |>.congr
    fun n => (finite R x hm N he hk hp i hi n).symm)).2

end RenewableSelfRevision.HistoricalTransitionAudit.Tree
