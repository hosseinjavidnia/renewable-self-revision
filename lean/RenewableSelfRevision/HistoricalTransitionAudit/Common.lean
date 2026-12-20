import RenewableSelfRevision.HistoricalTransitionAudit.Offspring
import RenewableSelfRevision.EntranceAudit.Exponential

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Tree
open Real MeasureTheory ProbabilityTheory Finset HistoricalDynamics.Shared Predictor Set
open Filter Topology
variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem mixed {m t s : ℝ} (hm : 0<m) (ht : 0<t) (hs : 0≤s) :
    (∫ y in Ioi (0:ℝ), (t/m)*exp (-(t/m)*y)*∑' r,
      poisson (y*t) r*(1-s)^r) = 1-m*s/(1+m*s) := by
  have hc : 0<t/m+t*s := by positivity
  have hh (y : ℝ) : (t/m)*exp (-(t/m)*y)*∑' r,poisson (y*t) r*(1-s)^r =
      (t/m)*exp (-(t/m+t*s)*y) := by
    rw [(HistoricalDynamics.Descendants.poissonPGF _ _).tsum_eq,mul_assoc,←exp_add]
    ring_nf
  simp_rw [hh]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc)]
  have he : 0<1+m*s := by positivity
  simp only [mul_zero,exp_zero,div_neg,neg_div,neg_neg]
  field_simp
  ring

def pg (μ : Measure Ω) (N : ℕ → Ω → ℕ) (n : ℕ) (s : ℝ) :=
  ∫ ω, (1-s)^N n ω ∂μ

def FromRate (μ : Measure Ω) (N : ℕ → Ω → ℕ) (m : ℕ → ℝ) :=
  ∀ n s, 0≤s → s≤1 → pg μ N (n+1) s = pg μ N n (m n*s/(1+m n*s))

omit [IsFiniteMeasure μ] in
theorem conditional {N : ℕ → Ω → ℕ} {m : ℕ → ℝ} (hp : ∀ i,0<m i) {t : ℝ}
    (ht : 0<t)
    (law : ∀ n s, 0≤s → s≤1 →
      pg μ N (n+1) s = ∫ ω,
        (∫ y in Ioi (0:ℝ), (t/m n)*exp (-(t/m n)*y)*∑' r,
          poisson (y*t) r*(1-s)^r) ^ N n ω ∂μ) :
    FromRate μ N m := by
  intro n s hs hs'
  rw [law n s hs hs',mixed (hp n) ht hs]
  rfl

theorem unit {l : List ℝ} (h : ∀ x∈l,0<x) : 0<reaches l ∧ reaches l≤1 := by
  induction l with
  | nil => simp [reaches]
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))).1
    rw [reaches]
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).2 (by linarith)⟩

omit [IsFiniteMeasure μ] in
theorem constant {N : ℕ → Ω → ℕ} {m : ℕ → ℝ} (hp : ∀ i,0<m i)
    (law : FromRate μ N m) (hi : ∀ ω,N 0 ω=1) (n : ℕ) :
    pg μ N n 1 = μ.real univ * (1-reaches ((List.range n).map m)) := by
  have step (k : ℕ) (l : List ℝ) (hl : ∀ x∈l,0<x) :
      pg μ N k (reaches l)=μ.real univ *
        (1-reaches (((List.range k).map m)++l)) := by
    induction k generalizing l with
    | zero => simp [pg,hi,smul_eq_mul]
    | succ k ih =>
      rw [law _ _ (unit hl).1.le (unit hl).2,List.range_succ,List.map_append,List.append_assoc]
      exact ih (m k::l) (by simp [hp];exact hl)
  simpa [reaches] using step n [] (by simp)

theorem conditionalCohort (R : Ω → V → V → Prop) (x : V)
    (hm : ∀ n,MeasurableSet (living R x n))
    (N : ℕ → Ω → ℕ) (he : ∀ n ω,ω ∈ living R x n ↔ N n ω≠0)
    {m : ℕ → ℝ} (hp : ∀ i,0<m i) (law : FromRate μ N m) (hi : ∀ ω,N 0 ω=1) (n : ℕ) :
    μ.real (living R x n) = μ.real univ * (∑ i ∈ range (n+1),(product m i)⁻¹)⁻¹ := by
  have ht := constant hp law hi n
  have hg : (fun ω => (1-(1:ℝ))^N n ω) = (living R x n)ᶜ.indicator 1 := by
    ext ω
    by_cases h : ω ∈ living R x n
    · simp [h,(he n ω).mp h]
    · have hh : N n ω=0 := by simpa [he] using h
      simp [h,hh]
  unfold pg at ht
  rw [hg,integral_indicator_one (hm n).compl,measureReal_compl (hm n),
    finiteLaw m hp n] at ht
  linarith

theorem conditionalRay (R : Ω → V → V → Prop) (x : V)
    (h : ∀ ω y, {z | R ω y z}.Finite) (hm : ∀ n,MeasurableSet (living R x n))
    (N : ℕ → Ω → ℕ) (he : ∀ n ω,ω ∈ living R x n ↔ N n ω≠0)
    {m : ℕ → ℝ} (hp : ∀ i,0<m i) (law : FromRate μ N m) (hi : ∀ ω,N 0 ω=1) :
    μ.real (continued R x) = μ.real univ * (Shifts.R m)⁻¹ := by
  have hl := conditionalLimit (f:=fun i => (product m i)⁻¹)
    (fun _ => inv_pos.mpr (prod_pos fun _ _ => hp _))
  apply (eventual R x h hm ?_).2
  simp_rw [conditionalCohort R x hm N he hp law hi,Shifts.Rsum hp]
  rcases hl with ⟨_,hl,_⟩|⟨hs,hl⟩
  · exact hl.const_mul _
  rw [tsum_eq_zero_of_not_summable hs,inv_zero]
  exact hl.const_mul _

end RenewableSelfRevision.HistoricalTransitionAudit.Tree
