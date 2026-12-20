import RenewableSelfRevision.Family.Threshold
noncomputable section
namespace RenewableSelfRevision.Family
open MeasureTheory Filter Topology Set
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {N : Ω → ℕ} {x : ℝ} {S : ℕ → Set Ω}

omit [IsProbabilityMeasure μ] in
theorem finite_mix (hN : Measurable N) {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hc : ∀ k, ∫ z in {w | N w = k}, f z ∂μ =
      ∫ z in {w | N w = k}, g z ∂μ) :
    ∫ z, f z ∂μ = ∫ z, g z ∂μ := by
  let B := fun k => {w | N w = k}
  have hm (k : ℕ) : MeasurableSet (B k) := hN (measurableSet_singleton k)
  have he : ⋃ k, B k = univ := by ext w; simp [B]
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j h
    exact disjoint_left.mpr fun w hi hj => h (Eq.trans (Eq.symm hi) hj)
  have hh := integral_iUnion hm hd (hf.integrableOn (s:=⋃ k, B k))
  have hk := integral_iUnion hm hd (hg.integrableOn (s:=⋃ k, B k))
  rw [he,setIntegral_univ] at hh hk
  rw [hh,hk]
  exact tsum_congr hc

/-- S n denotes having at least one member n generations later. The
conditional independence and restart law is for all k branches jointly,
written unnormalized so it also covers empty strata. -/
structure Law (μ : Measure Ω) (N : Ω → ℕ) (S : ℕ → Set Ω) : Prop where
  obs : Measurable N
  paid : Integrable (fun z => (N z:ℝ)) μ
  here : S 0 = univ
  seen : ∀ n, MeasurableSet (S n)
  decreasing : Antitone S
  split : ∀ n k, μ.real ({w | N w = k} ∩ (S (n+1))ᶜ) =
    μ.real {w | N w = k} * ∏ _i : Fin k, μ.real (S n)ᶜ

namespace Law
variable (L : Law μ N S)

theorem unit (n : ℕ) : μ.real (S n) ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one⟩

include L

theorem successor (n : ℕ) :
    μ.real (S (n+1)) = next μ N (μ.real (S n)) := by
  let p := μ.real (S n)
  have hh := (integrable_const (μ:=μ) (1:ℝ)).indicator (L.seen (n+1)).compl
  have hp := (integrable_const (μ:=μ) (1:ℝ)).sub (ni L.obs L.paid (unit (μ:=μ) (S:=S) n))
  have hs : (∫ w, (S (n+1))ᶜ.indicator (fun _ => (1:ℝ)) w ∂μ) =
      ∫ w, 1-(1-(1-p)^(N w)) ∂μ := by
    apply finite_mix L.obs hh hp
    intro k
    rw [setIntegral_indicator (L.seen (n+1)).compl,setIntegral_const,smul_eq_mul,mul_one,
      L.split,Finset.prod_const, Finset.card_univ,Fintype.card_fin,
      measureReal_compl (L.seen n),measureReal_univ_eq_one]
    rw [←smul_eq_mul,←setIntegral_const]
    apply setIntegral_congr_fun (L.obs (measurableSet_singleton k))
    intro z hz
    change N z = k at hz
    simp [hz]
  rw [integral_indicator_const _ (L.seen _).compl,smul_eq_mul,mul_one,
    measureReal_compl (L.seen _),measureReal_univ_eq_one,
    integral_sub (integrable_const (1:ℝ)) (ni L.obs L.paid (unit (μ:=μ) (S:=S) n))] at hs
  simpa [next,p] using hs

theorem lives (h : ¬∀ᵐ z ∂μ, N z = 1) :
    0 < μ.real (⋂ n, S n) ↔ 1 < mean μ N := by
  apply criterion L.obs L.paid h (p:=fun n => μ.real (S n))
    (by simp [L.here]) unit L.successor
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (L.seen i).nullMeasurableSet)
      L.decreasing ⟨0,measure_ne_top μ _⟩)

end Law
end RenewableSelfRevision.Family
