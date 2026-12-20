import RenewableSelfRevision.Soft.Block
import RenewableSelfRevision.Soft.Repeat
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Reserve Coefficient Joint Upper
variable {S A X ι E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ)
  {G : Set (ι → ℝ)} {γ r p : ℝ} {e : ℝ → ℝ}

theorem price_rate (hy : Q.center o (Q.row Y) = 0)
    (hg : Geometry G γ) (hp : 0 ≤ p) (hp' : p < 1)
    (he : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hr : fullPressure (ContinuousLinearMap.pi ℓ) G (Q.driver o (Q.correct o Y)) g < r)
    (K : ℝ) :
    ∃ a < r, ∀ᶠ B in atTop, ∃ d : ℝ, ∀ (R : Rule S A X) (x : X → ι → ℝ),
      Rules Q R G ((1+e B)*B) K (lines ℓ Y) (marks g Y) x →
      ∀ n : ℕ, dominates Q R p B⁻¹ n (exp (n*(a/B^2)+d)) := by
  let L := Q.driver o (Q.correct o Y)
  let W := ContinuousLinearMap.pi ℓ
  have ha := (full_limit W G L g hg.down hg.nn hg.compact.isClosed hg.pos hg.box).eventually_lt_const hr
  obtain ⟨T,hl,hT⟩ := (ha.and (eventually_gt_atTop (0:ℝ))).exists
  have hm := (Real.log_lt_iff_lt_exp (full_pos W G L g hg.down hg.nn
    hg.compact.isClosed hg.pos hg.box hT.le)).mp ((div_lt_iff₀ hT).mp hl)
  rw [full_eq _ _ _ _ hT.le hg.compact.isClosed,mul_comm r T] at hm
  obtain ⟨a,har,m,hmu,hmb⟩ := exponent_margin hT hm
  obtain ⟨U,_,hu⟩ := finite_bound (fun ia : S × A => marks g Y ia.1 ia.2)
  have hc := block (X:=X) Q o Y ℓ g hy hT hg hp hp' he hn hmu K
  refine ⟨a,har,?_⟩
  filter_upwards [hc,hmb,horizon_positive hT,eventually_gt_atTop (0:ℝ)]
    with B hB hmB htB hb
  refine ⟨(horizon T B:ℝ) * |B⁻¹*max U K-a/B^2|,fun R x s n => ?_⟩
  have hd : dominates Q R p B⁻¹ (horizon T B) (exp ((horizon T B:ℝ)*(a/B^2))) :=
    fun i z v hv => ((hB R x s i z v hv).trans hmB).le
  apply hd.all_times htB hp hp'.le (inv_pos.mpr hb).le _ n
  intro i t b j u y c h
  cases c with
  | false =>
    rw [(s.ref _ _ _ _ _ _ h).1]
    exact ((le_abs_self _).trans (hu (i,b))).trans (le_max_left ..)
  | true => exact (s.changed _ _ _ _ _ _ h).1.trans (le_max_right ..)

end RenewableSelfRevision.Soft
