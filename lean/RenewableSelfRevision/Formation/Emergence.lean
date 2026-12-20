import RenewableSelfRevision.Formation.Assembly

open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Formation

variable {S : Type} [MeasurableSpace S]

def funded (E : Set S) (stock : S → ℕ) (B : ℕ) :=
  E ∩ {s | stock s ∈ Icc 1 B}

omit [MeasurableSpace S] in
theorem fresh (E : Set S) (stock : S → ℕ) (B : ℕ) (s : S) (hs : s ∈ funded E stock B) :
    E ∩ {t | stock t = Renewal.endStock B (stock s) 1 1} ⊆ funded E stock B := by
  rintro t ⟨ht,h⟩
  have hh : stock s ∈ Icc 1 B := hs.2
  change stock t = _ at h
  rw [(Renewal.fresh_fits hh.1 hh.2).1] at h
  exact ⟨ht, show stock t ∈ Icc 1 B by rwa [h]⟩

/-- Site mass through covered entry. Hardware, clock and binding factors
are paid before the first challenge. -/
theorem installation {d D : ℕ} {x y c p₀ γ pA geometry processor : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hp : 0 < p₀)
    (hγ : 0 < γ) (ha : 0.995 < pA)
    (hg : c*x^2*y^d ≤ geometry) (hw : p₀^D/2 ≤ processor)
    (μ : Measure S) (E : Set S) (B : ℕ) (stock : S → ℕ)
    (hm : ENNReal.ofReal (geometry * processor * γ * pA) ≤ μ (funded E stock B)) :
    0 < c*x^2*y^d*(p₀^D/2)*γ*pA ∧
    ENNReal.ofReal (c*x^2*y^d*(p₀^D/2)*γ*pA) ≤ μ (funded E stock B) := by
  have hA : 0 < pA := by linarith
  have hG := le_trans (by positivity) hg
  exact ⟨by positivity, (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul hg hw (by positivity) hG) hγ.le) hA.le)).trans hm⟩

/-- Reversal kernel with independent opportunity and fresh receipt.
The conditional installed mass is measured on the paid reversal branch.
No global error probability is subtracted again as time proceeds. -/
theorem emergence (i : Plant) (μ : Measure S) (E : Set S) (B : ℕ) (stock : S → ℕ)
    (hE : MeasurableSet (funded E stock B)) (J : Kernel S S)
    {u q x y c p₀ γ pA : ℝ} {d D : ℕ} (hu : 0 < u) (hq : 0 < q)
    (hentry : 0 < c*x^2*y^d*(p₀^D/2)*γ*pA ∧
      ENNReal.ofReal (c*x^2*y^d*(p₀^D/2)*γ*pA) ≤ μ (funded E stock B))
    (installed : S → ℝ)
    (hK : ∀ s ∈ funded E stock B, i.lower ≤ installed s)
    (hstep : ∀ s ∈ funded E stock B, ENNReal.ofReal (u/2 * installed s * q) ≤
      J s (E ∩ {t | stock t = Renewal.endStock B (stock s) 1 1})) (m : ℕ) :
    let a := c*x^2*y^d*(p₀^D/2)*γ*pA*(u*q*i.lower/2)^m
    0 < a ∧ ENNReal.ofReal a ≤
      Renewal.advance (List.replicate m J) μ (funded E stock B) := by
  have hi := (Plant.bounds i).1
  have h := hentry.1
  have hJ : ∀ s ∈ funded E stock B, ENNReal.ofReal (u*q*i.lower/2) ≤ J s (funded E stock B) := by
    intro s hs
    refine le_trans ?_ ((hstep s hs).trans (measure_mono (fresh E stock B s hs)))
    exact ENNReal.ofReal_le_ofReal (by
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK s hs) hu.le) hq.le])
  have hbound := Renewal.advance_lower (List.replicate m J) μ hE
    (p := ENNReal.ofReal (u*q*i.lower/2)) fun K hK => by
      obtain rfl := (List.mem_replicate.mp hK).2
      exact hJ
  rw [List.length_replicate] at hbound
  dsimp only
  refine ⟨by positivity, ?_⟩
  rw [ENNReal.ofReal_mul h.le, ENNReal.ofReal_pow (by positivity), mul_comm]
  exact (mul_le_mul' le_rfl hentry.2).trans hbound

theorem finite_service (i : Plant) (μ : Measure S) (hμ : μ univ ≤ 1) (P : Kernel S S)
    (hu : ∀ s, P s univ ≤ ENNReal.ofReal i.upper) (n : ℕ) :
    Renewal.advance (List.replicate n P) μ univ ≤ ENNReal.ofReal (i.upper^n) := by
  have hh := Renewal.advance_upper (List.replicate n P) μ
    (d := ENNReal.ofReal i.upper) fun K hK => by
      obtain rfl := (List.mem_replicate.mp hK).2
      exact hu
  rw [List.length_replicate] at hh
  rw [ENNReal.ofReal_pow (show 0 ≤ i.upper by cases i <;> norm_num [Plant.upper])]
  exact hh.trans (mul_le_of_le_one_right' hμ)

theorem no_immortality (i : Plant) (μ : Measure S) (hμ : μ univ ≤ 1) (P : Kernel S S)
    (hu : ∀ s, P s univ ≤ ENNReal.ofReal i.upper)
    {survival : ℝ≥0∞}
    (h : ∀ n, survival ≤ Renewal.advance (List.replicate n P) μ univ) :
    survival = 0 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ i.upper by cases i <;> norm_num [Plant.upper]) (Plant.bounds i).2.2.2.2.1
  have he : survival ≤ ENNReal.ofReal 0 := ge_of_tendsto' (ENNReal.tendsto_ofReal ht)
    (fun n => (h n).trans (finite_service i μ hμ P hu n))
  simpa using he

end RenewableSelfRevision.Formation
