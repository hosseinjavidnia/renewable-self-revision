import RenewableSelfRevision.Soft.Menu

noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Coefficient Joint Upper
open scoped InnerProductSpace
variable {S A X ι E V : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def window (test : ℕ → ℝ → V → Prop) (g : V →L[ℝ] ℝ) :=
  ∃ D : ℝ, ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ v, test n ε v → -(D*ε*n) ≤ g v

variable {Q : Law S A} (o : S) {Y : S → A → E}
    {ℓ : ι → E →L[ℝ] ℝ} {P : E →L[ℝ] V}
    {b p γ K r : ℝ} {u : S → ℝ} {t : V →L[ℝ] ℝ}
    {G : Set (ι → ℝ)} {e : ℝ → ℝ} {test : ℕ → ℝ → V → Prop} {Z : Entry.Experiment}

theorem upper (h : admissible_mass Q Y ℓ P b u t p G e K X test Z)
    (hy : Q.center o (Q.row Y) = 0)
    (hg : Geometry G γ) (hp : 0 ≤ p) (hp' : p < 1)
    (he : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (ht : window test t) (z : V) (hz : window test (innerSL ℝ z))
    (hr : pressureAt Q o Y ℓ P G z < r) : Entry.EventuallyBelow Z b r := by
  obtain ⟨U,_,hu⟩ := finite_bound u
  obtain ⟨D,hD⟩ := projected (X:=X) Q Y ℓ P G K (innerSL ℝ z)
  obtain ⟨a,ha,ha'⟩ := price_rate (X:=X) Q o Y ℓ (priceMap P z) hy hg hp hp' he hn hr D
  obtain ⟨C,hC⟩ := ht
  obtain ⟨L,hL⟩ := hz
  filter_upwards [h,ha',eventually_gt_atTop (0:ℝ)] with B hB haB hb
  obtain ⟨d,hd⟩ := haB
  have hh : b+a/B^2 < b+r/B^2 := by gcongr
  filter_upwards [self_mem_nhdsWithin, remove_costs hh (C+B⁻¹*L) (d+2*U)] with ε hε he'
  filter_upwards [he'] with n hn'
  refine hB ε hε n _ (exp_pos _).le ?_
  intro R x hs i y v hv
  let k := U+(C+B⁻¹*L)*ε*n
  have hw (j : S) (m : V) (hm : test n ε m) :
      0 ≤ u j + k + t m + B⁻¹*innerSL ℝ z m := by
    unfold k
    linarith only [(abs_le.mp (hu j)).1,hC n _ hε _ hm,
      mul_le_mul_of_nonneg_left (hL n _ hε _ hm) (inv_pos.mpr hb).le]
  have hw' := reprice Q R b u t p _ _ _ _ hw hv
  have hv' := hd _ x (hD R x _ hs) n _ _ _ hw'
  rw [div_le_iff₀ (show 0 < inverseCost b u t (innerSL ℝ z) B⁻¹ k n i 0 from exp_pos _)] at hv'
  refine hv'.trans ?_
  rw [inverseCost,map_zero,map_zero,← exp_add]
  unfold k
  exact exp_le_exp.mpr (by linarith only [hn',(abs_le.mp (hu i)).2])

theorem estimates {W D : Type*} [Fintype D]
    {f : W → List D → ℝ} {F : ℝ → ℝ → W → List D → Prop}
    (h : admissible_mass Q Y ℓ P b u t p G e K X test Z)
    (hy : Q.center o (Q.row Y) = 0)
    (hg : Geometry G γ) (hp : 0 ≤ p) (hp' : p < 1)
    (he : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (ht : window test t)
    (hz : ∀ r > threshold Q o Y ℓ P G, ∃ z, window test (innerSL ℝ z) ∧ pressureAt Q o Y ℓ P G z < r)
    (hf : Upper.Bounds f F b (threshold Q o Y ℓ P G))
    (hz' : Entry.Growing Z) (hl : Entry.LowerTest f F Z) :
    Entry.Estimates Z b (threshold Q o Y ℓ P G) := by
  refine ⟨hz',fun r hr => ?_,fun r hr => ?_⟩
  · obtain ⟨z,hw,hz⟩ := hz r hr
    exact upper o h hy hg hp hp' he hn ht z hw hz
  obtain ⟨a,ha,ha'⟩ := exists_between hr
  exact hl.above (hf.lower a ha') ha

end RenewableSelfRevision.Soft
