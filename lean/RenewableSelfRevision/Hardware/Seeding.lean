import RenewableSelfRevision.Hardware.Droplet
import RenewableSelfRevision.Hardware.Hits
import RenewableSelfRevision.Hardware.Coverage

open Real Set MeasureTheory ProbabilityTheory Filter Topology RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Hardware.Droplet

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def coverage (R S : Set Ω) := μ.real (R ∩ S) / μ.real R

/-- R is the event of structural support, S the event of a seeded
starting type. The law μ is exposed before subsequent physical clocks.
A route is for the first supported and seeded droplet in a fixed ordering.
Allow the true continuation P to include other successful paths. -/
theorem dynamic (R S : Set Ω) (P : Ω → ℝ) (hP : Integrable P μ)
    (h0 : ∀ x, 0 ≤ P x) (h : MeasurableSet (R ∩ S))
    {u r b δ w : ℝ} {n : ℕ} (hu : 0 < u) (hr : 0 < r) (hd : 0 < δ)
    (hpath : ∀ x ∈ R ∩ S, ∃ p, Route r b δ n w p ∧ u * p ≤ P x) :
    let q := u*((r*δ*exp (-b*δ))^n * exp (-b*w))
    0 < q ∧ μ.real R * coverage μ R S * q ≤ ∫ x, P x ∂μ := by
  intro q
  have he : μ.real R * coverage μ R S = μ.real (R ∩ S) := by
    by_cases hz : μ.real R = 0
    · have h' := measureReal_mono (μ := μ) (inter_subset_left (s := R) (t := S))
      rw [hz] at h' ⊢
      rw [zero_mul]
      exact le_antisymm measureReal_nonneg h'
    exact mul_div_cancel₀ _ hz
  refine ⟨by unfold q;positivity,?_⟩
  rw [he, ← smul_eq_mul,←integral_indicator_const q h]
  apply integral_mono ((integrable_const q).indicator h) hP
  intro x
  by_cases hx : x ∈ R ∩ S
  · obtain ⟨p,hp,hb⟩ := hpath x hx
    rw [Set.indicator_of_mem hx]
    exact (mul_le_mul_of_nonneg_left (hp.bound hr hd) hu.le).trans hb
  rw [Set.indicator_of_notMem hx]
  exact h0 x

/-- Exact seed coverage test conditional on the chemistry. The probability
law here is the one given R. Use only a positive probability R for this test. -/
theorem covered (hit : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (hit i))
    {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1)
    (hh : ∀ i < n, 0 < remain μ hit i → q/n ≤ hazard μ hit i) :
    0 < 1-exp (-q) ∧ 1-exp (-q) ≤ 1 - (1-q/n)^n ∧
    1-(1-q/n)^n ≤ μ.real (⋃ i ∈ Finset.range n, hit i) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hb : q/n ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hq.1.le hp.le,(div_le_one hp).mpr
    (hq.2.trans (by exact_mod_cast hn))⟩
  refine ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hq.1)),?_,
    sufficient μ hit hm n hb hh⟩
  simpa only [mul_div_cancel₀ _ hp.ne'] using (Scale.elementary hb n).1

theorem pairwise {I : Type*} [Fintype I] (hit : I → Set Ω)
    (hm : ∀ i, MeasurableSet (hit i)) (hn : 0 < Fintype.card I)
    {q : ℝ} (hq : 0 < q)
    (h : ∀ i, μ.real (hit i) = q/Fintype.card I)
    (hi : ∀ i j, i ≠ j → μ.real (hit i ∩ hit j) = μ.real (hit i)*μ.real (hit j)) :
    q/(1+q) ≤ μ.real (⋃ i, hit i) := by
  have hh := (pairwise_seed μ hit hn h hi hm).2.2
  rw [div_le_iff₀ (by positivity)]
  have he := mul_nonneg (measureReal_nonneg (μ := μ) (s := ⋃ i, hit i))
    (mul_nonneg (show 0 ≤ 1/(Fintype.card I:ℝ) by positivity) (sq_nonneg q))
  apply (mul_le_mul_iff_right₀ hq).mp
  linarith

/-- A common seed type can satisfy every one-droplet marginal while
preventing reliable dynamic access. For any event requiring the copying
mark of that type, this is a direct union bound on its joint atoms. -/
theorem same {I : Type*} [Fintype I] (hn : 0 < Fintype.card I)
    (seed copy : I → Set Ω) (E : Set Ω) {q p : ℝ}
    (hs : ∀ i, μ.real (seed i) = q/Fintype.card I) (hc : ∀ i, μ.real (copy i) = p)
    (hi : ∀ i, μ.real (seed i ∩ copy i) = μ.real (seed i)*μ.real (copy i))
    (h : E ⊆ ⋃ i, seed i ∩ copy i) :
    μ.real E ≤ q*p := by
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast hn
  refine (measureReal_mono h).trans ((measureReal_iUnion_fintype_le _).trans_eq ?_)
  simp [hi,hs,hc,← mul_assoc,mul_div_cancel₀ _ hp.ne']

end RenewableSelfRevision.Hardware.Droplet
