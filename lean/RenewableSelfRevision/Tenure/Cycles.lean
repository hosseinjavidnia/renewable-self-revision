import RenewableSelfRevision.Tenure.Reachable
import RenewableSelfRevision.Formation.Reward

noncomputable section
namespace RenewableSelfRevision.Tenure
open Matrix Finset Formation Sparse Filter Topology MeasureTheory
open scoped Classical
variable {S D Ω : Type*} [Fintype S] [DecidableEq S] [Fintype D]
  [MeasurableSpace Ω] {μ : Measure Ω}

structure Site (S D : Type*) [Fintype S] [DecidableEq S] where
  Q : D → Matrix S S ℝ
  α : D → S → ℝ
  τ : D → S → ℝ
  nn : ∀ i, NN (Q i)
  hn : ∀ i, 0 ≤ α i
  hp : ∀ i j, 0 < τ i j
  finite : ∀ i, Summable (fun n : ℕ => payoff (α i) ((Q i)^n) (τ i))

namespace Site
variable (P : Site S D)

def due (f : D → S → ℝ) (n : ℕ) :=
  ∑ i, payoff (P.α i) ((P.Q i)^n) (f i)

def earned (f : D → S → ℝ) :=
  ∑ i, payoff (P.α i) (visits (live (P.Q i) (P.α i))) (f i)

theorem rewards (f : D → S → ℝ) : HasSum (P.due f) (P.earned f) :=
  hasSum_sum fun i _ => paid_visits (P.nn i) (P.hn i) (P.hp i) (P.finite i) _

/-- A nonnegative reward on each attempted period, including the last
attempt, plus any nonoperating startup or clearance charge. -/
structure Bill (μ : Measure Ω) (f : D → S → ℝ) (X : Ω → ℝ) (b : ℝ) where
  item : ℕ → Ω → ℝ
  setup : Ω → ℝ
  nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ item n ω
  hi : ∀ n, Integrable (item n) μ
  hs : Integrable setup μ
  hb : ∫ ω, setup ω ∂μ = b
  charged : ∀ n, ∫ ω, item n ω ∂μ = P.due f n
  whole : ∀ᵐ ω ∂μ, X ω = setup ω + ∑' n, item n ω

theorem Bill.mean {b : ℝ} {f : D → S → ℝ} {X : Ω → ℝ}
    (h : P.Bill μ f X b) (hx : Integrable X μ) :
    ∫ ω, X ω ∂μ = b + P.earned f := by
  have hh : Summable (fun n => ∫ ω, ‖h.item n ω‖ ∂μ) := by
    refine (P.rewards f).summable.congr fun n => ?_
    rw [←h.charged]
    exact integral_congr_ae ((h.nn n).mono fun _ hn => (Real.norm_of_nonneg hn).symm)
  have he := hasSum_integral_of_summable_integral_norm h.hi hh
  simp_rw [h.charged] at he
  have hs : P.earned f = ∫ ω, ∑' n, h.item n ω ∂μ := (P.rewards f).unique he
  rw [hs,add_comm b,←sub_eq_iff_eq_add]; rw (occs:=.pos [1]) [←h.hb,←integral_sub hx h.hs]
  exact integral_congr_ae (h.whole.mono fun ω hw => by simp [hw])

theorem elapsed {N : ℝ → ℕ} {Y : ℕ → ℝ} (h : ∀ᶠ t in atTop, t ≤ Y (N t+1)) :
    Tendsto N atTop atTop := by
  rw [tendsto_atTop]
  intro k
  obtain ⟨i,_,hi⟩ := exists_max_image (Finset.range (k+1)) Y ⟨0,by simp⟩
  filter_upwards [h,eventually_gt_atTop (Y i)] with t ht hu
  by_contra! hh
  exact hu.not_ge (ht.trans (hi _ (mem_range.mpr (by omega))))


theorem limit {X Y : ℕ → Ω → ℝ} {f g : D → S → ℝ} {a b : ℝ}
    (hx : Cycles μ X) (hy : Cycles μ Y)
    (hu : P.Bill μ f (X 0) a) (hv : P.Bill μ g (Y 0) b)
    (T : Ω → ℕ → ℝ) (N : Ω → ℝ → ℕ) (u v : Ω → ℝ → ℝ) (hp : 0 < b+P.earned g)
    (hn : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, t ≤ T ω (N ω t+1))
    (hu' : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop,
      accrued X ω (N ω t) ≤ u ω t ∧ u ω t ≤ accrued X ω (N ω t+1))
    (hv' : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop,
      accrued Y ω (N ω t) ≤ v ω t ∧ v ω t ≤ accrued Y ω (N ω t+1)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => u ω t/v ω t) atTop (𝓝 ((a+P.earned f)/(b+P.earned g))) := by
  rw [←hv.mean P hy.finite] at hp
  rw [←hu.mean P hx.finite,←hv.mean P hy.finite]
  refine reward_ratio hx hy N u v hp ?_ hu' hv'
  filter_upwards [hn] with ω h
  exact elapsed h

end Site
end RenewableSelfRevision.Tenure
