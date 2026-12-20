import RenewableSelfRevision.Exchange.Gradient
import RenewableSelfRevision.Learning.Precision

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Commit

def exposure (R p : ℝ → ℝ) (x : V) (e : Bool) (v : Rows)
    (j : Bool) (i : Fin 4) (t : ℝ) :=
  if j then mean (R (x false) * chance e (p (x true+t))) v i
  else mean (R (x false+t) * chance e (p (x true))) v i

def jac (f : Fin 4 → ℝ → ℝ) (i : Fin 4) := deriv (f i) 0

variable {R p : ℝ → ℝ} {D d : ℝ} {x : V} {e : Bool}

theorem exact_first (hR : HasDerivAt R D (x false))
    (p : ℝ → ℝ) (w v : Rows) (e : Bool) :
    Learning.gradient w (jac (exposure R p x e v false)) =
      g₁ D (p (x true)) e (volume w v) := by
  have hh : HasDerivAt (fun t => R (x false+t)) D 0 := by
    have hu : HasDerivAt R D (x false+0) := by simpa
    simpa [Function.comp_def] using hu.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (x false))
  have hg (i : Fin 4) : jac (exposure R p x e v false) i =
      D * chance e (p (x true)) * (1+v i) :=
    (((hh.mul_const _).mul_const _).const_add (-1)).deriv
  simp only [Learning.gradient,hg,volume,g₁,mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem exact_second (hp : HasDerivAt p d (x true))
    (R : ℝ → ℝ) (w v : Rows) (e : Bool) :
    Learning.gradient w (jac (exposure R p x e v true)) =
      g₂ (R (x false)) d e (volume w v) := by
  have hh : HasDerivAt (fun t => p (x true+t)) d 0 := by
    have hu : HasDerivAt p d (x true+0) := by simpa
    simpa [Function.comp_def] using hu.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (x true))
  have hg (i : Fin 4) : jac (exposure R p x e v true) i =
      R (x false) * (sign e*d) * (1+v i) :=
    ((((chance_derivative hh e).const_mul _).mul_const _).const_add (-1)).deriv
  simp only [Learning.gradient,hg,volume,g₂,mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Each row retains both transfer radii and a finite-difference remainder. -/
theorem rowwise (f : Fin 4 → ℝ → ℝ) {h : ℝ} (hh : 0 < h)
    (M xp xm sp sm a b V r : Rows)
    (hf : ∀ i, ContDiff ℝ 3 (f i))
    (hd : ∀ i, ∀ z ∈ Icc (-h) h, |iteratedDeriv 3 (f i) z| ≤ M i)
    (tp : ∀ i, |sp i - f i h| ≤ a i) (tm : ∀ i, |sm i - f i (-h)| ≤ b i)
    (ep : ∀ i, |xp i - sp i| ≤ 2*V i*r i) (em : ∀ i, |xm i - sm i| ≤ 2*V i*r i) :
    ∀ i, |(xp i-xm i)/(2*h)-jac f i| ≤
      2*V i*r i/h + (a i+b i)/(2*h) + M i*h^2/6 :=
  fun i => paid_difference hh (hf i) (hd i) (tp i) (tm i) (ep i) (em i)

theorem measured (hR : HasDerivAt R D (x false)) (hp : HasDerivAt p d (x true))
    (hr : 0 < R (x false)) (hy : p (x true) ∈ Ioo (0:ℝ) 1) (hD : 0 < D) (hd : 0 < d)
    {w v : Rows} (hw : ∀ i, 0 ≤ w i) (hv : 0 < volume w v)
    {j k δ η : Rows}
    (hj : ∀ i, |j i-jac (exposure R p x e v false) i| ≤ δ i)
    (hk : ∀ i, |k i-jac (exposure R p x e v true) i| ≤ η i) :
    let a := g₁ D (p (x true)) e (volume w v)
    let b := g₂ (R (x false)) d e (volume w v)
    let g := rateRow w j k
    |g false-a| ≤ ∑ i,w i*δ i ∧ |g true-b| ≤ ∑ i,w i*η i ∧
    ((∑ i,w i*δ i) < |a| → g false < 0) ∧
    ((∑ i,w i*η i) < |b| → sign e * g true < 0 ∧
      ∀ᶠ α : ℝ in 𝓝[>] 0, target R p e x < target R p e (x+P ((-α) • g))) := by
  intro a b g
  have h₀ := weighted_error _ _ _ _ hw hj
  have h₁ := weighted_error _ _ _ _ hw hk
  rw [exact_first hR] at h₀
  rw [exact_second hp] at h₁
  obtain ⟨hl,hu⟩ := signs hr hD hd hy hv e
  refine ⟨h₀,h₁,fun h => ((stored_sign h₀ h).resolve_left (fun H => hl.not_gt H.1)).2,?_⟩
  intro h
  have he : sign e * g true < 0 := by
    change sign e * Learning.gradient w k < 0
    rcases stored_sign h₁ h with H|H <;> cases e <;> simp [sign] at hu ⊢ <;> linarith
  exact ⟨he,small_step hr hp hd he⟩

end RenewableSelfRevision.Exchange
