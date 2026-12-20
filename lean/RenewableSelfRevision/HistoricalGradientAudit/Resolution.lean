import RenewableSelfRevision.HistoricalGradientAudit.Batch

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Module
open scoped ENNReal NNReal RealInnerProductSpace
variable {Ω I D : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    [Fintype I] [Fintype D]
    {J : V D →L[ℝ] V I} {K : Ω → V D →L[ℝ] V I} {α ε δ r γ σ b h L B : ℝ} {n : ℕ}

theorem repeatedCost {c : ℝ} (pay : Fin n → D → ℝ) (hp : ∀ i j, c ≤ pay i j) :
    (n:ℝ) * Fintype.card D * c ≤ ∑ i, ∑ j, pay i j := by
  calc
    _ = ∑ _i : Fin n, ∑ _j : D, c := by simp [mul_assoc]
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j

theorem signal {z l : ℝ} (hn : 0 < (n:ℝ)) (hz : 0 < z)
    (hh : 0 < h) (hl : 0 ≤ l)
    (hs : 2*B^2*l/(h^2*z^2) < n) :
    B/h*√(2*l/n) < z := by
  apply lt_of_pow_lt_pow_left₀ 2 hz.le
  rw [mul_pow,div_pow,sq_sqrt (by positivity)]
  have he := (div_lt_iff₀ (by positivity : 0 < h^2*z^2)).mp hs
  field_simp
  linarith

theorem amplitude {R S z v : ℝ} (hr : 0 < R) (hs : 0 < S)
    (he : z = (γ-L*R^2/2)/(R*S)-L*h/2) :
    0 < γ - S*(L*h/2+v)*R - L*R^2/2 ↔ v < z := by
  rw [he,lt_sub_iff_add_lt (a:=v),lt_div_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

variable [Nonempty I] [Nonempty D] {R z : ℝ}

theorem resolved (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1) (hr : 0 < R)
    (hh : 0 < h) (he : z = (γ-L*R^2/2)/(R*scale I D)-L*h/2) (hz : 0 < z)
    (hs : 2*B^2*log (2*Fintype.card (I × D)/α)/(h^2*z^2) < n) :
    0 < γ - scale I D*(L*h/2+B/h*width I D n α)*R - L*R^2/2 := by
  have hc : 1 ≤ (Fintype.card (I × D) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (I × D) from Fintype.card_pos)
  have hl := log_nonneg ((le_div_iff₀ ha.1).mpr
    (show 1*α ≤ 2*Fintype.card (I × D) by linarith [ha.2]))
  exact (amplitude hr (by unfold scale; positivity) he).mpr (signal hn hz hh hl hs)

def AllCone (J K : V D →L[ℝ] V I) (R γ L : ℝ) :=
  ∀ (f : I → V D → ℝ) (x u : V D) (A : I → ℝ → V D →L[ℝ] ℝ),
    (∀ i, ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (f i) (A i t) (x+t • u)) →
    (∀ i, ∀ t ∈ Icc (0:ℝ) 1, ‖A i t-A i 0‖ ≤ L*‖t • u‖) →
    (∀ i, A i 0 = (EuclideanSpace.proj i).comp J) →
    ‖u‖ ≤ R → (∀ i, γ ≤ K u i) →
    univ.inf' univ_nonempty (fun i => f i x) < univ.inf' univ_nonempty (fun i => f i (x+u))

theorem works [DecidableEq D] {Y : I × D → Fin n → Ω → ℝ} {y : I × D → ℝ}
    (hind : ∀ p, iIndepFun (Y p) μ)
    (hm : ∀ p i, Measurable (Y p i)) (hB : 0 ≤ B)
    (hb : ∀ p i ω, |Y p i ω| ≤ B) (hy : ∀ p i, ∫ ω, Y p i ω ∂μ = y p)
    (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (hl : 0 ≤ L)
    (hx : ∀ p ω, col (K ω) p = (∑ i, Y p i ω)/(n*h))
    (hJ : ∀ p, |y p/h - col J p| ≤ L*h/2)
    (hr : 0 < R) (he : z = (γ-L*R^2/2)/(R*scale I D)-L*h/2) (hz : 0 < z)
    (hs : 2*B^2*log (2*Fintype.card (I × D)/α)/(h^2*z^2) < n) :
    Certified μ α (fun ω => AllCone J (K ω) R γ L) := by
  apply confidence
  refine le_trans (measureReal_mono ?_) (finiteDifference hind hm hB hb hy hn ha hh hl hx hJ)
  intro ω hf
  by_contra hv
  have hω : ‖K ω-J‖ ≤ scale I D*(L*h/2+B/h*width I D n α) := by
    rw [norm_sub_rev]
    exact le_of_not_gt hv
  exact hf (fun _ _ _ _ hd hq hj hu hk =>
    coneMinimum hd hq hj hω hu hl hk (resolved hn ha hr hh he hz hs))

end RenewableSelfRevision.HistoricalGradientAudit
