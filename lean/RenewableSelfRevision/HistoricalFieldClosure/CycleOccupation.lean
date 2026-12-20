import RenewableSelfRevision.HistoricalFieldClosure.Covariance

/-! Continuous-time occupation for every finite start of a right-continuous
realization. The two-time identity is derived from the kernel law. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]
variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)
variable {Ω' : Type*} [mΩ : MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {X : Ω' → ℝ → E ι} {x : E ι}
    (h : Stopping.Realization μ ℱ X (P m c G hr))
    (hX : ∀ s ≥ 0, Measurable[ℱ s] (fun ω => X ω s))
    (hx : ∀ᵐ ω ∂μ, X ω 0 = x)

include h hX hx in
theorem two_times (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t)
    {f : E ι → ℝ} (hf : Continuous f) (hp : Test f) (L : ℝ) :
    (∫ ω, (f (X ω s)-L)*(f (X ω t)-L) ∂μ) =
      ∫ y, (f y-L)*(eval m c G hr (t-s) f y-L) ∂P m c G hr s x := by
  have hm (u : ℝ) : Measurable (fun ω => X ω u) :=
    h.1.comp (measurable_id.prodMk measurable_const)
  have he (u) : Test (fun ω => f (X ω u)) := ⟨hp.1.comp (hm u),fun _ => hp.2 _⟩
  have hg := test m c G hr hp (t-s)
  have hk : Test (fun ω => eval m c G hr (t-s) f (X ω s)) :=
    ⟨hg.1.comp (hm s),fun _ => hg.2 _⟩
  refine Eq.trans (Stopping.centered (ℱ:=ℱ) s (he s) (he t) hk
    (hp.1.comp (hX s hs)) (hg.1.comp (hX s hs)) ?_ L) ?_
  · intro B hB
    have hu := h.2.2 s (t-s) hs (sub_nonneg.mpr ht) B hB f hf hp.2
    rwa [add_sub_cancel] at hu
  rw [← Stopping.marginal h hx hs]
  exact (integral_map (hm _).aemeasurable
    (show Measurable (fun y => (f y-L)*(eval m c G hr (t-s) f y-L))
      from (hp.1.sub measurable_const).mul (hg.1.sub measurable_const)).aestronglyMeasurable).symm

include h hX hx in
theorem occupation [Nonempty ι] (hG : ∀ z, G.read z ≤ 1) (hg : ∀ z, 0 < G.read z)
    {a B : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ (m i).a)
    (hb : 0 ≤ B) (hc : ∀ phase, ∑ i, c phase i ^ 2 ≤ B^2)
    {π₀ : Measure (E ι)} [IsProbabilityMeasure π₀] (hi : Stationary m c G hr π₀)
    {f : E ι → ℝ} (hf : Continuous f) (hp : Test f) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => (∫ u in Ioc 0 t, f (X ω u)) / t) atTop
      (𝓝 (∫ y, f y ∂π₀)) := by
  obtain ⟨S,hV,hK,hS⟩ := skeleton m c G hr hG hg ha hm hb hc
  obtain ⟨δ,ρ,ν,hgeo,_,hl,_,_,_,hu,_⟩ := S.conclusion x
  have he : π₀ = ν := hu _ inferInstance (by
    intro g hg
    simp only [Skeleton.eval,hS]
    exact hi _ (Nat.cast_nonneg 1) g hg)
  rw [← he] at hl
  have hd := (channels hr).drift G (fixed Unit) m c ha hm hb hc
  have hF : Test (Function.uncurry (fun ω t => f (X ω t))) :=
    ⟨hf.measurable.comp h.1,fun _ => hp.2 _⟩
  have hh (n : ℕ) (g : E ι → ℝ) : S.eval n g = eval m c G hr n g := by
    funext y
    rw [Skeleton.eval,hS n]
    rfl
  refine Skeleton.ergodic hgeo hl x (fun t => P m c G hr t x)
    (fun t ht => by rw [hV]; exact (hd x ht).1) ?_ (eval m c G hr)
    (fun _ _ _ hg => test m c G hr hg _) ?_ (fun _ _ _ _ => rfl) hF hp ?_
  · intro t ht
    rw [hV,hK]
    have h1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht)
    refine (hd x ht).2.trans (add_le_add (mul_le_of_le_one_left (Vpos x) h1) ?_)
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (exp_pos _).le)
  · intro t ht g hg n z
    rw [hh,hh,← semigroup m c G hr (Nat.cast_nonneg n) ht z (hg.int _),
      ← semigroup m c G hr ht (Nat.cast_nonneg n) z (hg.int _),add_comm]
  intro s t hs ht l
  refine (two_times m c G hr h hX hx s t hs ht hf hp l).trans ?_
  have hq : 0 ≤ t-s-⌊t-s⌋₊ := sub_nonneg.mpr (Nat.floor_le (sub_nonneg.mpr ht))
  rw [hh]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← semigroup m c G hr (Nat.cast_nonneg _) hq y (hp.int _),add_sub_cancel]

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
