import RenewableSelfRevision.Ensemble.Regions
import RenewableSelfRevision.Ensemble.Mixed

open Real Set MeasureTheory Finset Matrix Filter Topology
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Bearing RenewableSelfRevision.Sparse RenewableSelfRevision.Supply
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Collar V} {M : Hardware.Marks V μ} {x y a z : ℝ} {L : Set Ω}
    {m d : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {b u q l D : ℝ}
    (T : Machine S b u q l D)

/-- Cylinder masses of actual histories, classified by current covered
state. Histories inside a cell may have different hidden coordinates. -/
structure TraceRows (μ : Measure Ω) (R : ℕ → Set Ω) where
  ends : ℕ → S → Set Ω
  meas : ∀ n i, MeasurableSet (ends n i)
  split : ∀ n, Pairwise (Function.onFun Disjoint (ends n))
  inside : ∀ n i, ends n i ⊆ R n
  first : ∀ i, T.ν i ≤ μ.real (ends 0 i)
  next : ∀ n i j, μ.real (ends n i)*(u*q*T.J i j) ≤
    μ.real (ends n i ∩ ends (n+1) j)

theorem cylinder {R : ℕ → Set Ω} (H : T.TraceRows μ R) (n : ℕ) :
    T.repeated q n ≤ μ.real (R n) := by
  let A := (u*q) • T.J
  have he (k : ℕ) : ∀ i, (T.ν ᵥ* (A^k)) i ≤ μ.real (H.ends k i) := by
    induction k with
    | zero => simpa using H.first
    | succ k ih =>
      intro j
      rw [pow_succ,←vecMul_vecMul,vecMul,dotProduct]
      have hd : Pairwise (Function.onFun Disjoint
        (fun i => H.ends k i ∩ H.ends (k+1) j)) :=
        fun _ _ h => (H.split k h).mono inter_subset_left inter_subset_left
      refine le_trans (sum_le_sum (g:=fun i => μ.real (H.ends k i ∩ H.ends (k+1) j)) ?_) ?_
      · intro i _
        exact (mul_le_mul_of_nonneg_right (ih i)
          (mul_nonneg (mul_nonneg T.hu.1.le T.hq.1.le) (T.marked i j))).trans (H.next k i j)
      rw [←measureReal_iUnion_fintype hd (fun i => (H.meas k i).inter (H.meas _ _))]
      exact measureReal_mono (iUnion_subset fun _ => inter_subset_right)
  rw [repeated,survival,dotProduct_mulVec]
  simp only [dotProduct,Pi.one_apply,mul_one]
  refine (sum_le_sum (fun i _ => he n i)).trans ?_
  rw [←measureReal_iUnion_fintype (H.split n) (H.meas n)]
  exact measureReal_mono (iUnion_subset (H.inside n))

theorem common_entry (H : Feed C M x y a z L) (hm : C.sites.card ≤ m)
    (h : C.gap d) (hd : 1 ≤ d) (p : C.graph.Walk C.outer C.port)
    (hp : p.length = d) (c : Lane.Limits) (t : List Lane.Need)
    {F : Set Ω} {γ pA p₀ : ℝ} (hγ : 0 < γ) (ha : 0 < pA)
    (ht : c.Chain μ (L ∩ M.pattern C.sites (C.sitesFor p .renew)) t F)
    (hν : γ*pA*μ.real F ≤ ∑ i, T.ν i) {N : ℕ} (h₀ : 0 < p₀)
    (hL : p₀^N/2 ≤ μ.real L)
    {R : ℕ → Set Ω} (hr : T.TraceRows μ R)
    (hu : ∀ n, 2 ≤ n → R n ⊆ L ∩ Sites.enabled C M .renew) :
    ∃ k > (0:ℝ), (∀ n, 2 ≤ n →
      μ.real (R n) ∈ Icc
       (k * (x^2*y^d) * (p₀^N/2) * γ*pA*(u*q*l/2)^n)
       (μ.real L*((m.choose d:ℝ)*(x^2*y^d)))) ∧
    (∀ n : ℕ, 0 < k * (x^2*y^d) * (p₀^N/2) * γ*pA*(u*q*l/2)^n) ∧
    (∀ n, 0 < T.returns n) ∧ Tendsto T.returns atTop (𝓝 0) := by
  have he := T.installed H hm h hd p hp c t hγ.le ha.le ht hν R (T.cylinder hr) hu
  have hv := T.hb.trans (T.profitable.1.trans_le T.profitable.2.1)
  have hc := T.profitable.2.2.1.trans_lt T.profitable.2.2.2
  have hk := (he 2 le_rfl).1
  have hx := H.hx
  have hy := H.hy
  have h1 := T.hu.1
  have h2 := T.hq.1
  have h3 := T.hb.trans T.hl
  refine ⟨_,hk,fun n hn => ?_,fun n => by positivity,T.paid.pos hv,
    vanishes ⟨hv,hc⟩ (as_comparable T.paid)⟩
  refine ⟨le_trans ?_ (he n hn).2.1,(he n hn).2.2⟩
  rw [mul_right_comm _ (x^2*y^d)]
  gcongr

end RenewableSelfRevision.Ensemble.Machine
