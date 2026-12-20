import RenewableSelfRevision.HistoricalGradientAudit.Rows

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Module
open scoped ENNReal NNReal RealInnerProductSpace
variable {Ω I D : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    [Fintype I] [Fintype D]
    {J : V D →L[ℝ] V I} {K : Ω → V D →L[ℝ] V I} {α ε δ r γ σ b h L B : ℝ} {n : ℕ}

def scale (I D : Type*) [Fintype I] [Fintype D] :=
  √((Fintype.card I:ℝ)*Fintype.card D)

def Ready (J K : V D →L[ℝ] V I) (δ r : ℝ) :=
  ‖J-K‖ ≤ δ ∧
  finrank ℝ (LinearMap.range (keep K r).toLinearMap) =
    finrank ℝ (LinearMap.range J.toLinearMap) ∧ Learning.Projector (gate K r) ∧
  (∀ x, ‖K (gate K r x)‖ ≤ δ*‖gate K r x‖) ∧
  (∀ x, ‖J (gate K r x)‖ ≤ 2*δ*‖gate K r x‖)

/-- A measurable witness, even if a universally quantified conclusion or a
    pathwise bounded bias is not known to be measurable. -/
def Certified (μ : Measure Ω) (α : ℝ) (P : Ω → Prop) :=
  ∃ E, MeasurableSet E ∧ 1-α ≤ μ.real E ∧ ∀ ω ∈ E, P ω

theorem confidence {P : Ω → Prop} (h : μ.real {ω | ¬ P ω} ≤ α) :
    Certified μ α P := by
  let B := {ω | ¬ P ω}
  have hm := measurableSet_toMeasurable μ B
  refine ⟨_,hm.compl,?_,fun ω hw => Classical.byContradiction (fun he => hw (subset_toMeasurable μ B he))⟩
  rw [measureReal_compl hm,measureReal_univ_eq_one,Measure.real,measure_toMeasurable]
  exact sub_le_sub_left h _

variable [DecidableEq D]

def misses (J : V D →L[ℝ] V I) (K : Ω → V D →L[ℝ] V I) (ε : ℝ) :=
  {ω | ∃ p, ε < |col (K ω) p - col J p|}

theorem passes {ω : Ω} (h : ω ∉ misses J K ε) :
    ∀ p, |col (K ω) p - col J p| ≤ ε :=
  fun p => le_of_not_gt (fun hp => h ⟨p,hp⟩)

theorem coverage (he : 0 ≤ ε) (h : μ.real (misses J K ε) ≤ α) :
    μ.real {ω | scale I D * ε < ‖J - K ω‖} ≤ α := by
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  by_contra hb
  have ht := operatorRadius he (passes hb)
  rw [norm_sub_rev] at ht
  exact not_lt_of_ge ht hω

theorem stability (he : 0 ≤ ε) (h : μ.real (misses J K ε) ≤ α)
    (hg : Gap J γ) (hm : scale I D * ε ≤ r) (ht : scale I D * ε + r < γ) :
    Certified μ α (fun ω => Ready J (K ω) (scale I D * ε) r) := by
  apply confidence
  refine le_trans (measureReal_mono ?_) (coverage he h)
  intro ω hb
  by_contra hn
  have hz : ‖J-K ω‖ ≤ scale I D * ε := le_of_not_gt hn
  exact hb ⟨hz,learned hz hg hm ht⟩

abbrev width (I D : Type*) [Fintype I] [Fintype D] (n : ℕ) (α : ℝ) :=
  HistoricalFormation.radius α (Fintype.card (I × D)) n

variable [Nonempty I] [Nonempty D]
    {hits β : I × D → ℕ → Ω → ℝ} {Y : I × D → Fin n → Ω → ℝ} {y : I × D → ℝ}

theorem collected (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1) (hs : 0 ≤ σ)
    (hc : ∀ p, Centered μ F n σ (hits p))
    (hb : ∀ p i, i < n → ∀ ω, |β p i ω| ≤ b)
    (hx : ∀ p ω, col (K ω) p = (∑ i ∈ range n, (col J p + β p i ω + hits p i ω))/n) :
    μ.real (misses J K (b+σ*width I D n α)) ≤ α :=
  measured (t:=col J) (est:=fun p ω => col (K ω) p) hn ha hs hc hb hx

theorem identified (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1)
    (hs : 0 ≤ σ) (hb0 : 0 ≤ b)
    (hc : ∀ p, Centered μ F n σ (hits p))
    (hb : ∀ p i, i < n → ∀ ω, |β p i ω| ≤ b)
    (hx : ∀ p ω, col (K ω) p = (∑ i ∈ range n, (col J p + β p i ω + hits p i ω))/n)
    (hg : Gap J γ) (hd : δ = scale I D * (b+σ*width I D n α)) (ht : 2*δ < γ) :
    Certified μ α (fun ω => Ready J (K ω) δ δ) := by
  have he : 0 ≤ b+σ*width I D n α := add_nonneg hb0 (mul_nonneg hs (sqrt_nonneg _))
  subst δ
  exact stability he (collected hn ha hs hc hb hx) hg le_rfl (by linarith)

theorem finiteDifference (hind : ∀ p, iIndepFun (Y p) μ)
    (hm : ∀ p i, Measurable (Y p i)) (hB : 0 ≤ B)
    (hb : ∀ p i ω, |Y p i ω| ≤ B) (hy : ∀ p i, ∫ ω, Y p i ω ∂μ = y p)
    (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (hl : 0 ≤ L)
    (hx : ∀ p ω, col (K ω) p = (∑ i, Y p i ω)/(n*h))
    (hJ : ∀ p, |y p/h - col J p| ≤ L*h/2) :
    μ.real {ω | scale I D * (L*h/2+B/h*width I D n α) < ‖J - K ω‖} ≤ α := by
  apply coverage (add_nonneg (by positivity) (mul_nonneg (by positivity) (sqrt_nonneg _)))
  unfold misses
  simp_rw [hx]
  exact paired hind hm hB hb hy hn ha hh hJ

omit [Nonempty I] [Nonempty D] in
theorem directionalBias {f : I → V D → ℝ} {x : V D}
    {A : I × D → ℝ → V D →L[ℝ] ℝ}
    (hh : 0 < h)
    (hd : ∀ p, ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (f p.1) (A p t)
      (x+t • h • EuclideanSpace.single p.2 (1:ℝ)))
    (hl : ∀ p, ∀ t ∈ Icc (0:ℝ) 1, ‖A p t-A p 0‖ ≤ L*‖t • h • EuclideanSpace.single p.2 (1:ℝ)‖)
    (hj : ∀ p, A p 0 = (EuclideanSpace.proj p.1).comp J)
    (hy : ∀ p, y p = f p.1 (x+h • EuclideanSpace.single p.2 (1:ℝ))-f p.1 x) :
    ∀ p, |y p/h - col J p| ≤ L*h/2 := by
  intro p
  have he : ‖EuclideanSpace.single p.2 (1:ℝ)‖ = 1 := by simp
  have hb := pairBias hh he (hd p) (hl p)
  rw [hj] at hb
  rw [hy]
  exact hb

end RenewableSelfRevision.HistoricalGradientAudit
