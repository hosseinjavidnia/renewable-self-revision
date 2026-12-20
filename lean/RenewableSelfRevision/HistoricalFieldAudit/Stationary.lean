import RenewableSelfRevision.HistoricalFieldAudit.Limit

/-! No moment assumption on an invariant probability. Continuous-time transfer by commutation. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit.Skeleton
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] {S : Skeleton E} {π : Measure E}

def Invariant (S : Skeleton E) (π : Measure E) : Prop :=
  ∀ f, Test f → (∫ x, S.eval 1 f x ∂π) = ∫ x, f x ∂π

def Limit (S : Skeleton E) (π : Measure E) : Prop :=
  ∀ z f M, Test f M → Tendsto (fun n => S.eval n f z) atTop (𝓝 (∫ y, f y ∂π))

theorem Invariant.all (h : S.Invariant π) {f} (hf : Test f) (n) :
    (∫ x, S.eval n f x ∂π) = ∫ x, f x ∂π := by
  induction n with
  | zero => simp [S.eval_zero f hf.1]
  | succ n ih =>
    have e : S.eval (n+1) f = S.eval 1 (S.eval n f) := by
      rw [add_comm]
      exact funext (S.semigroup f hf _ _)
    rw [e,h _ (S.test hf n),ih]

theorem Limit.stationary (h : S.Limit π) (x : E) : S.Invariant π := by
  intro f hf
  apply tendsto_nhds_unique (h x _ _ (S.test hf 1))
  refine ((h x _ _ hf).comp (tendsto_add_atTop_nat 1)).congr' ?_
  exact Eventually.of_forall fun n => S.semigroup f hf n 1 x

theorem Limit.unique (h : S.Limit π) [IsProbabilityMeasure π]
    {ν : Measure E} [IsProbabilityMeasure ν] (hi : S.Invariant ν) : ν = π := by
  ext A hA
  let f := A.indicator (1 : E → ℝ)
  have hf : Test f := Test.ind hA
  have ht : Tendsto (fun n => ∫ x, S.eval n f x ∂ν) atTop
      (𝓝 (∫ _x, (∫ z, f z ∂π) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (S.test hf n).1.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg ((S.test hf n).2 x).1]
        exact ((S.test hf n).2 x).2)
      (Eventually.of_forall fun x => h x f _ hf)
  simp only [hi.all hf,integral_const,measureReal_univ_eq_one,one_smul] at ht
  have he := tendsto_nhds_unique tendsto_const_nhds ht
  unfold f at he
  rw [integral_indicator_one hA,integral_indicator_one hA] at he
  exact (measureReal_eq_measureReal_iff).mp he

theorem Limit.truncated (h : S.Limit π) [IsProbabilityMeasure π] (x : E) (n : ℕ) :
    (∫ y, min (S.V y) (n:ℝ) ∂π) ≤ S.K := by
  let f (y) := min (S.V y) (n:ℝ)
  have hf : Test f n :=
    ⟨S.Vm.min measurable_const,fun y => ⟨le_min (S.Vp y) (Nat.cast_nonneg _),min_le_right ..⟩⟩
  have ht : Tendsto (fun i : ℕ => S.q^i * S.V x + S.K) atTop (𝓝 S.K) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one S.qp S.qu).mul_const (S.V x)).add_const S.K
  exact le_of_tendsto_of_tendsto (h x f _ hf) ht (Eventually.of_forall fun i =>
    (integral_mono (hf.int (S.P i x)) (S.finite i x)
      (fun _ => min_le_left _ _)).trans (S.moment_bound x i))

theorem Limit.moment (h : S.Limit π) [IsProbabilityMeasure π] (x : E) :
    Integrable S.V π ∧ (∫ y, S.V y ∂π) ≤ S.K := by
  let f (n : ℕ) (y) := min (S.V y) (n:ℝ)
  have hf (n : ℕ) : Test (f n) n :=
    ⟨S.Vm.min measurable_const,fun y => ⟨le_min (S.Vp y) (Nat.cast_nonneg _),min_le_right ..⟩⟩
  have he (y) : ENNReal.ofReal (S.V y) = ⨆ n, ENNReal.ofReal (f n y) := by
    apply le_antisymm
    · obtain ⟨n,hn⟩ := exists_nat_ge (S.V y)
      exact le_iSup_of_le n (by simp [f,min_eq_left hn])
    exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left ..)
  have hm : (∫⁻ y, ENNReal.ofReal (S.V y) ∂π) ≤ ENNReal.ofReal S.K := by
    simp_rw [he]
    rw [lintegral_iSup (fun n => (hf n).1.ennreal_ofReal)
      (fun n k hnk y => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hnk)))]
    refine iSup_le fun n => ?_
    have hp : (0:E → ℝ) ≤ᵐ[π] f n := Eventually.of_forall fun y => ((hf n).2 y).1
    have hu : (∫ y, f n y ∂π) ≤ S.K := h.truncated x n
    rw [integral_eq_lintegral_of_nonneg_ae hp (hf n).1.aestronglyMeasurable] at hu
    have hd := (hasFiniteIntegral_iff_ofReal hp).mp ((hf n).int π).2
    exact (ENNReal.ofReal_toReal hd.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hu)
  have hp : (0:E → ℝ) ≤ᵐ[π] S.V := Eventually.of_forall S.Vp
  refine ⟨⟨S.Vm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
    (hm.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp S.Vm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal S.Kp hm

/-- If a Markov operator Q preserves the test class and commutes with the skeleton,
the limiting law is automatically invariant under Q, including fractional time steps. -/
theorem Limit.commuting (h : S.Limit π) (x : E)
    (Q : (E → ℝ) → E → ℝ) (hq : ∀ f, Test f → Test (Q f))
    (hQ : ∀ f, Test f → ∀ n y, S.eval n (Q f) y = Q (S.eval n f) y)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (he : ∀ f, Test f → Q f x = ∫ y, f y ∂μ) {f : E → ℝ} (hf : Test f) :
    (∫ y, Q f y ∂π) = ∫ y, f y ∂π := by
  have h1 := h x _ _ (hq f hf)
  have h2 : Tendsto (fun n => ∫ y, S.eval n f y ∂μ) atTop
      (𝓝 (∫ _y, (∫ z, f z ∂π) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (S.test hf n).1.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg ((S.test hf n).2 y).1]
        exact ((S.test hf n).2 y).2)
      (Eventually.of_forall fun y => h y f _ hf)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at h2
  exact tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall fun n => by
    dsimp only
    rw [hQ f hf n x,he _ (S.test hf n)]))

end RenewableSelfRevision.HistoricalFieldAudit.Skeleton
