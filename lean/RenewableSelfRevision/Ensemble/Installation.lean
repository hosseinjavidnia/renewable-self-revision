import RenewableSelfRevision.Ensemble.Trench
import RenewableSelfRevision.Ensemble.Readmission

open Real Set MeasureTheory Finset Matrix
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Bearing RenewableSelfRevision.Sparse
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Collar V} {M : Hardware.Marks V μ} {x y a z : ℝ} {L : Set Ω}
    {m d : ℕ}

namespace Feed
variable (H : Feed C M x y a z L)
include H

/-- Pulses can include bonds and holding windows before the wall
or exchange actions. The event bounds are unconditional. -/
theorem founding (hm : C.sites.card ≤ m) (h : C.gap d) (hd : 1 ≤ d)
    (p : C.graph.Walk C.outer C.port) (hp : p.length = d)
    (c : Lane.Limits) (t : List Lane.Need) (e : Bearing.Need) {F : Set Ω}
    (ht : c.Chain μ (hardware L e ∩ M.pattern C.sites (C.sitesFor p e)) t F) :
    c.chance t * (μ.real (hardware L e)*(a^(grains d e)*z^m)*(x^lip e*y^extra d e))
      ≤ μ.real F :=
  (mul_le_mul_of_nonneg_left (H.sufficient hm h hd p hp e) (c.positive _).le).trans
    (c.path μ ht Subset.rfl)

/-- A certified family of two captures, two layers per seat, one fair
alignment, a maintenance race and six shell additions. Include holds in
each strobe, and any extra startup windows as additional pulses. -/
def seats : List Lane.Need := List.replicate 6 .strobe ++ [.coin,.strobe] ++
    List.replicate 6 .strobe

theorem factory (hm : C.sites.card ≤ m) (h : C.gap d) (hd : 1 ≤ d)
    (p : C.graph.Walk C.outer C.port) (hp : p.length = d)
    (c : Lane.Limits) (t : List Lane.Need) (e : Bearing.Need) {F E : Set Ω}
    (ht : c.Chain μ (hardware L e ∩ M.pattern C.sites (C.sitesFor p e)) t F)
    (hf : F ⊆ E) (he : E ⊆ hardware L e ∩ Sites.enabled C M e) :
    μ.real E ∈ Icc
      (c.chance t * (μ.real (hardware L e)*(a^(grains d e)*z^m)*(x^lip e*y^extra d e)))
      (μ.real (hardware L e)*((m.choose (extra d e):ℝ)*(x^lip e*y^extra d e))) :=
  ⟨(H.founding hm h hd p hp c t e ht).trans (measureReal_mono hf),
    (measureReal_mono he).trans (H.upper hm h hd e)⟩
end Feed

namespace Machine
variable {S : Type*} [Fintype S] [DecidableEq S] {b u q l D : ℝ}
    (T : Machine S b u q l D)

/-- Retain the preassigned flags in the mass. Receipt f = 1 for the
first-turn assay, f = q for replacement of consumed stock on every turn. -/
def repeated (f : ℝ) (n : ℕ) := survival ((u*f) • T.J) T.ν n

theorem exercise {f : ℝ} (hf : 0 ≤ f) (n : ℕ) :
    (∑ i, T.ν i)*(u*f*l/2)^n ≤ T.repeated f n := by
  have hn : NN ((u*f) • T.J) := fun i j =>
    mul_nonneg (mul_nonneg T.hu.1.le hf) (T.marked i j)
  have he : (u*f*l/2) • (1:S→ℝ) ≤ ((u*f) • T.J) *ᵥ 1 := by
    rw [smul_mulVec]
    intro i
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (T.turns i) (mul_nonneg T.hu.1.le hf)
  have hu := T.hu.1
  have hl := T.hb.trans T.hl
  have hg := subvector hn (by positivity) he n
  rw [sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (T.init i)
  simpa using hg i

theorem installed (H : Feed C M x y a z L) (hm : C.sites.card ≤ m)
    (h : C.gap d) (hd : 1 ≤ d) (p : C.graph.Walk C.outer C.port)
    (hp : p.length = d) (c : Lane.Limits) (t : List Lane.Need)
    {F : Set Ω} {γ pA : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ pA)
    (ht : c.Chain μ (L ∩ M.pattern C.sites (C.sitesFor p .renew)) t F)
    (hν : γ*pA*μ.real F ≤ ∑ i, T.ν i)
    (R : ℕ → Set Ω) (hl : ∀ n, T.repeated q n ≤ μ.real (R n))
    (hu : ∀ n, 2 ≤ n → R n ⊆ L ∩ Sites.enabled C M .renew) (n : ℕ) (hn : 2 ≤ n) :
    let k := c.chance t * (a^(d+2)*z^m)
    0 < k ∧ μ.real (R n) ∈ Icc
      (k * μ.real L * (x^2*y^d) * γ*pA*(u*q*l/2)^n)
      (μ.real L*((m.choose d:ℝ)*(x^2*y^d))) := by
  intro k
  have hz := H.hz.1
  have ha' := H.ha
  have hc := c.positive t
  have hh := H.founding hm h hd p hp c t .renew ht
  simp only [Feed.hardware,grains,Feed.lip,Feed.extra] at hh
  have hr := T.hu.1
  have hq := T.hq.1
  have hp := T.hb.trans T.hl
  refine ⟨by unfold k; positivity,?_,
    (measureReal_mono (hu n hn)).trans (H.upper hm h hd .renew)⟩
  apply le_trans _ ((T.exercise T.hq.1.le n).trans (hl n))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (le_of_eq (by unfold k; ring)).trans
    ((mul_le_mul_of_nonneg_left hh (mul_nonneg hγ ha)).trans hν)

end Machine
end RenewableSelfRevision.Ensemble
