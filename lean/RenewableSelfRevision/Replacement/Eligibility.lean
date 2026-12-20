import RenewableSelfRevision.Replacement.Lifetime
noncomputable section
namespace RenewableSelfRevision.Replacement
open Filter MeasureTheory Real Set
open scoped Classical
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r p T d w c : ℝ} {m : ℕ}

def toggle (x : ι → Bool) (s : Finset ι) : ι → Bool := fun i =>
  if i ∈ s then !(x i) else x i

theorem travel (x : ι → Bool) (s : Finset ι) :
    hammingDist x (toggle x s) = s.card := by
  have he : Finset.univ.filter (fun i => x i ≠ toggle x s i) = s := by
    ext i
    by_cases h : i ∈ s <;>simp [h,toggle]
  rw [hammingDist,he]

theorem requires (U V : Set (ι → Bool))
    (h : ∀ x ∈ U, ∀ y ∈ V, m ≤ hammingDist x y) (x : ι → Bool)
    (hx : x ∈ U) (f : Finset ι → ℝ)
    (hf : ∀ s, 0 < f s → toggle x s ∈ V) :
    ∀ s, 0 < f s → m ≤ s.card := by
  intro s hs
  rw [←travel x s]
  exact h x hx _ (hf s hs)

theorem funded (hw : 0 < w) (hc : w*r ≤ c) : r ≤ c/w :=
  (le_div_iff₀ hw).mpr ((mul_comm r w).trans_le hc)

theorem qualified (hw : 0 < w) (hc : 0 ≤ c)
    (P : Process μ T (c/w) p m ι) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (he : ∀ t ∈ Icc 0 T, ν.real (Ioi t) = exp (-(d*t)))
    (τ : Ω → ℝ) (hτ : Measurable τ)
    (ha : ∀ u ∈ Icc 0 T, P.N u = {z | τ z ≤ u}ᶜ)
    (hd : 0 < d) (hp : p ∈ Icc (0:ℝ) 1) (hT : 0 ≤ T)
    {A : Set (Ω × ℝ)} (hA : A ⊆ paidEvent T τ) :
    let k := (c/w)*tail (Fintype.card ι) m p
    (μ.prod ν).real A ≤ k/(k+d)*(1-exp (-((k+d)*T))) :=
  (measureReal_mono hA).trans (P.bound he τ hτ ha (by positivity) hd hp hT)
end RenewableSelfRevision.Replacement
