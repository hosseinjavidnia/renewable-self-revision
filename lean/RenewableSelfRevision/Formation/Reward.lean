import RenewableSelfRevision.Formation.Resolver
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.Calculus.Deriv.Inv

open Real Set Finset Filter MeasureTheory ProbabilityTheory Topology Function Matrix
noncomputable section
namespace RenewableSelfRevision.Formation

variable {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {l : Filter α} {n : α → ℕ} {u : α → ℝ} {a : ℝ}

theorem sandwiched {Y : ℕ → ℝ} (hn : Tendsto n l atTop)
    (hu : ∀ᶠ i in l, Y (n i) ≤ u i ∧ u i ≤ Y (n i+1))
    (h : Tendsto (fun j : ℕ => Y j / j) atTop (𝓝 a)) :
    Tendsto (fun i => u i / n i) l (𝓝 a) := by
  have he : Tendsto (fun j : ℕ => ((j:ℝ)+1)/j) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds.div_atTop (a := (1:ℝ)) tendsto_natCast_atTop_atTop)
    rw [← add_zero (1:ℝ)]
    apply (tendsto_const_nhds.add hh).congr'
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [add_div,div_self (by positivity : (j:ℝ) ≠ 0)]
    simp
  have hr : Tendsto (fun j : ℕ => Y (j+1) / j) atTop (𝓝 a) := by
    have hl := (h.comp (tendsto_add_atTop_nat 1)).mul he
    rw [mul_one] at hl
    apply hl.congr'
    filter_upwards with j
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp hn) (hr.comp hn)
    (hu.mono fun _ hi => div_le_div_of_nonneg_right hi.1 (by positivity))
    (hu.mono fun _ hi => div_le_div_of_nonneg_right hi.2 (by positivity))

structure Cycles (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop where
  finite : Integrable (X 0) μ
  independent : Pairwise ((IndepFun · · μ) on X)
  identical : ∀ i, IdentDistrib (X i) (X 0) μ μ

def accrued (X : ℕ → Ω → ℝ) (ω : Ω) (j : ℕ) := ∑ i ∈ range j, X i ω

/-- Two rewards read at a possibly random partial cycle. Dependence
between the two quantities in the same cycle is unrestricted. -/
theorem reward_ratio {X Y : ℕ → Ω → ℝ} (hx : Cycles μ X) (hy : Cycles μ Y)
    (N : Ω → α → ℕ) (u v : Ω → α → ℝ)
    (hp : 0 < ∫ ω, Y 0 ω ∂μ)
    (hn : ∀ᵐ ω ∂μ, Tendsto (N ω) l atTop)
    (hu : ∀ᵐ ω ∂μ, ∀ᶠ i in l,
      accrued X ω (N ω i) ≤ u ω i ∧ u ω i ≤ accrued X ω (N ω i+1))
    (hv : ∀ᵐ ω ∂μ, ∀ᶠ i in l,
      accrued Y ω (N ω i) ≤ v ω i ∧ v ω i ≤ accrued Y ω (N ω i+1)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => u ω i / v ω i) l
      (𝓝 ((∫ ω, X 0 ω ∂μ)/(∫ ω, Y 0 ω ∂μ))) := by
  filter_upwards [hn,hu,hv, strong_law_ae_real X hx.finite hx.independent hx.identical,
      strong_law_ae_real Y hy.finite hy.independent hy.identical] with ω hn hu hv h1 h2
  apply ((sandwiched hn hu h1).div (sandwiched hn hv h2) hp.ne').congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact div_div_div_cancel_right₀ (by positivity : (N ω i:ℝ) ≠ 0) _ _

theorem age {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (x y : S → ℝ) (ξ : ℝ) (j : ℕ) :
    payoff x ((ξ • P)^j) y = ξ^j * payoff x (P^j) y := by
  rw [smul_pow,payoff,payoff,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem share {x y w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    x/w < y/v ↔ x*v < y*w := div_lt_div_iff₀ hw hv

theorem derivative {x w : ℝ → ℝ} {dx dw q : ℝ}
    (hx : HasDerivAt x dx q) (hw : HasDerivAt w dw q) (hp : 0 < w q) :
    0 < deriv (x/w) q ↔ x q * dw < dx * w q := by
  rw [(hx.div hw hp.ne').deriv,lt_div_iff₀ (by positivity),zero_mul,sub_pos]

end RenewableSelfRevision.Formation
