import RenewableSelfRevision.Response.HalfNormal
import RenewableSelfRevision.Response.Route

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Response MeasureTheory ProbabilityTheory
open RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]
    {τ α δ n : ℝ}

theorem finite_strict {X : ℕ → Ω → ℝ} (h : Supermartingale X F μ)
    (hx : ∀ i ω, 0 < X i ω) (h0 : ∫ ω, X 0 ω ∂μ ≤ 1) {a : ℝ} (ha : 1 < a)
    (s : Finset ℕ) : μ.real (hit X a s) < 1 / a := by
  let t := s.sup id
  have ht : ∀ i ∈ s, i ≤ t := fun _ hi => Finset.le_sup (f:=id) hi
  have hpos := zero_lt_one.trans ha
  have he := ville_finset h hpos (fun i ω => (hx i ω).le) h0 s
  have hh : μ.real (hit X a s) < 1 := he.trans_lt ((div_lt_one hpos).mpr ha)
  have hc : 0 < μ (hit X a s)ᶜ := by
    have hu := measureReal_union_le (μ:=μ) (hit X a s) (hit X a s)ᶜ
    rw [Set.union_compl_self,measureReal_univ_eq_one] at hu
    exact (ENNReal.toReal_pos_iff.mp
      (show 0 < (μ (hit X a s)ᶜ).toReal from (show 0 < μ.real (hit X a s)ᶜ by linarith))).1
  have hp : 0 < ∫ ω in (hit X a s)ᶜ, X t ω ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ω => (hx t ω).le)
      (h.integrable t).integrableOn]
    simpa [show Function.support (X t) = Set.univ by
      ext ω;simp [Function.mem_support,(hx t ω).ne']] using hc
  rw [lt_div_iff₀ hpos,mul_comm]
  exact (lt_add_of_pos_right _ hp).trans_le ((ville_finset_balance h hpos.le s t ht).trans h0)

theorem fresh (T : Assay μ F) (hτ : 0 < τ) (h : T.Null) (ha : 0 < α)
    (v : ℕ → Ω → ℝ) (hv : ∀ k ω, v k ω ≤ formula τ (T.count k ω) (T.total k ω))
    (E : Set Ω) (he : ∀ ω ∈ E, ∃ k, 1/α ≤ v k ω) :
    (∀ ω, T.count 0 ω = 0 ∧ T.total 0 ω = 0 ∧ T.mix (half τ) 0 ω = 1) ∧
    μ.real E ≤ α := by
  letI := half_probability hτ
  refine ⟨fun ω => ?_,(measureReal_mono (fun ω hω => he ω hω)).trans
    (T.half_control hτ h ha hv)⟩
  simp [mix,wealth,evidence,total,count,retained,integral_const,measureReal_univ_eq_one]

theorem strict_release (T : Assay μ F) (hτ : 0 < τ) (h : T.Null)
    (ha : 0 < α) (ha' : α < 1) (s : Finset ℕ)
    (v : ℕ → Ω → ℝ) (hv : ∀ k ω, v k ω ≤ formula τ (T.count k ω) (T.total k ω)) :
    μ.real (hit v (1/α) s) < α := by
  letI := half_probability hτ
  have hh : hit v (1/α) s ⊆ hit (T.mix (half τ)) (1/α) s := by
    rintro ω ⟨k,hk,hv'⟩
    exact ⟨k,hk,(hv'.trans (hv k ω)).trans_eq (T.mix_formula hτ k ω).symm⟩
  have hp (k : ℕ) (ω : Ω) : 0 < T.mix (half τ) k ω := by
    rw [T.mix_formula hτ]
    exact formula_pos hτ (retained_nonneg T.toTrials k ω) _
  have ht : 1 < 1/α := (one_lt_div ha).mpr ha'
  refine (measureReal_mono hh).trans_lt ?_
  simpa only [one_div,inv_inv] using
    finite_strict (T.mix_super _ h (half_nn τ)) hp (by
      simp [mix,wealth,evidence,total,count,retained,integral_const,measureReal_univ_eq_one]) ht s


omit [IsProbabilityMeasure μ] in
theorem crossed (T : Assay μ F) (hτ : 0 < τ) (hδ : 0 < δ) (hα : 0 < α)
    (hn : 32/(3*δ^2)*(log (2/α)+log (1/(half τ).real (band δ))) ≤ n)
    (k : ℕ) (ω : Ω) (hc : T.count k ω = n) (hs : n*δ/2 ≤ T.total k ω) :
    1/α ≤ formula τ n (T.total k ω)/2 := by
  letI := half_probability hτ
  have hp : 0 ≤ n := hc ▸ retained_nonneg T.toTrials k ω
  have hh := (mix_threshold _ hδ hα (band_pos hτ hδ) hn).trans
    (T.mix_lower _ (half_nn τ) hδ hp k ω hc hs)
  rw [T.mix_formula hτ,hc] at hh
  rw [show 2/α = 2*(1/α) by ring] at hh
  linarith

theorem strict_detection (T : Assay μ F) (hτ : 0 < τ) (hδ : 0 < δ)
    (hd : T.Drift δ 2) (hα : 0 < α) (hpos : 0 < n)
    (hn : 32/(3*δ^2)*(log (2/α)+log (1/(half τ).real (band δ))) ≤ n)
    (s : Finset ℕ) (v : ℕ → Ω → ℝ)
    (hv : ∀ k ∈ s, ∀ ω, T.count k ω = n → formula τ n (T.total k ω)/2 ≤ v k ω) :
    μ.real {ω | ∃ k ∈ s, T.count k ω = n ∧ v k ω < 1/α} < exp (-(n*δ^2/8)) := by
  obtain ⟨U,hk,hu⟩ := hd
  let a := exp (n*δ^2/8)
  have he : {ω | ∃ k ∈ s, T.count k ω = n ∧ v k ω < 1/α} ≤ᵐ[μ]
      hit (capital U (-(δ/2))) a s := by
    filter_upwards [ae_all_iff.mpr hu] with ω hω
    rintro ⟨k,hks,hc,hv'⟩
    have hh : T.total k ω < n*δ/2 := lt_of_not_ge (fun hs =>
      hv'.not_ge ((crossed T hτ hδ hα hn k ω hc hs).trans (hv k hks ω hc)))
    have ht : retained U k ω = n := by simpa [retained,count,hk] using hc
    have hs : retained U k ω * δ + 2/2*centeredScore U k ω ≤ T.total k ω := by
      unfold retained centeredScore total increment
      rw [sum_mul,mul_sum,←sum_add_distrib,hk]
      apply sum_le_sum
      intro i _
      rcases T.keep_cases i ω with hx|hx
      · simp [hx]
      simpa only [hx,one_mul] using hω i hx
    rw [ht] at hs
    refine ⟨k,hks,?_⟩
    rw [capital,ht]
    have hi : centeredScore U k ω < -n*δ/2 := by linarith
    exact exp_le_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left hi hδ])
  have ha : 1 < a := one_lt_exp_iff.mpr (by positivity)
  rw [exp_neg,←one_div]
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae he)).trans_lt
    (finite_strict (trials_supermartingale U _) (fun _ _ => exp_pos _) (by
      simp [capital,centeredScore,retained,integral_const,measureReal_univ_eq_one]) ha s)


end RenewableSelfRevision.JointLearning


