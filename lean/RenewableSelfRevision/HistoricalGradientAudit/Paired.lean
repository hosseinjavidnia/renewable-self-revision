import RenewableSelfRevision.HistoricalGradientAudit.Noise
import RenewableSelfRevision.HistoricalFormation.Smooth

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter
open RenewableSelfRevision.HistoricalFormation
open scoped ENNReal NNReal
variable {Ω I : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
variable {n : ℕ} {B y d α h L : ℝ} {Y : Fin n → Ω → ℝ}

theorem centeredPairs (hind : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hB : 0 ≤ B) (hb : ∀ i ω, |Y i ω| ≤ B) (hy : ∀ i, ∫ ω, Y i ω ∂μ = y) :
    HasSubgaussianMGF (fun ω => ∑ i, (Y i ω-y)) (n * ‖B‖₊^2) μ := by
  let Z (i : Fin n) (ω : Ω) := Y i ω-y
  have hi : iIndepFun Z μ :=
    hind.comp (fun _ x => x-y) (fun _ => measurable_id.sub_const _)
  have hc (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : HasSubgaussianMGF (Z i) (‖B‖₊^2) μ := by
    have hu := hasSubgaussianMGF_of_mem_Icc (a:=-B) (b:=B) (μ:=μ) (hm i).aemeasurable
      (ae_of_all _ fun ω => abs_le.mp (hb i ω))
    have he : ‖B - -B‖₊/2 = ‖B‖₊ := by
      apply NNReal.eq
      simp [Real.norm_eq_abs,abs_of_nonneg hB,abs_of_nonneg (by linarith : 0 ≤ B+B)]
    rw [he,hy] at hu
    exact hu
  simpa [Z,nsmul_eq_mul] using HasSubgaussianMGF.sum_of_iIndepFun hi hc

theorem pairTail (hind : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hB : 0 ≤ B) (hb : ∀ i ω, |Y i ω| ≤ B) (hy : ∀ i, ∫ ω, Y i ω ∂μ = y)
    (hn : 0 < (n:ℝ)) (hd : 1 ≤ d) (ha : α ∈ Ioc (0:ℝ) 1) :
    μ.real {ω | n*B*radius α d n < |∑ i, (Y i ω-y)|} ≤ α/d := by
  have hα := ha.1
  have hp : 0 < d := by linarith
  rcases hB.eq_or_lt with h0|hpos
  · have hz (i : Fin n) (ω : Ω) : Y i ω = 0 := abs_nonpos_iff.mp ((hb i ω).trans h0.ge)
    have hne : 0 < n := by exact_mod_cast hn
    have hy' : y = 0 := by rw [← hy ⟨0,hne⟩]; simp [hz]
    simpa [hy',hz,← h0] using (show 0 ≤ α/d by positivity)
  have hh : 0 ≤ n*B*radius α d n := by unfold radius; positivity
  have hl := log_nonneg (show 1 ≤ 2*d/α from (le_div_iff₀ hα).mpr (by linarith [ha.2]))
  have hq : exp (-(n*B*radius α d n)^2/(2*((n*‖B‖₊^2 : ℝ≥0):ℝ))) = α/(2*d) := by
    have hp' : 0 ≤ 2*log (2*d/α)/n := by positivity
    rw [radius,mul_pow,sq_sqrt hp']
    simp only [NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow,coe_nnnorm,Real.norm_eq_abs,
      abs_of_pos hpos]
    rw [show -((n*B)^2*(2*log (2*d/α)/n))/(2*(n*B^2)) = -log (2*d/α) by field_simp]
    rw [exp_neg,exp_log (by positivity),inv_div]
  have hsub := centeredPairs hind hm hB hb hy
  have h1 := hsub.measure_ge_le hh
  have h2 := hsub.neg.measure_ge_le hh
  rw [hq] at h1 h2
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans (by field_simp; linarith)))
  intro ω hω
  simp only [mem_setOf_eq,mem_union,Pi.neg_apply] at hω ⊢
  rcases le_abs.mp hω.le with h|h
  · exact Or.inl h
  exact Or.inr (by linarith)

theorem paired [Fintype I] [Nonempty I] {Y : I → Fin n → Ω → ℝ} {y J : I → ℝ}
    (hind : ∀ j, iIndepFun (Y j) μ) (hm : ∀ j i, Measurable (Y j i))
    (hB : 0 ≤ B) (hb : ∀ j i ω, |Y j i ω| ≤ B) (hy : ∀ j i, ∫ ω, Y j i ω ∂μ = y j)
    (hn : 0 < (n:ℝ)) (ha : α ∈ Ioc (0:ℝ) 1) (hh : 0 < h)
    (hJ : ∀ j, |y j/h - J j| ≤ L*h/2) :
    μ.real {ω | ∃ j, L*h/2+B/h*radius α (Fintype.card I) n <
      |(∑ k, Y j k ω)/(n*h) - J j|} ≤ α := by
  let d : ℝ := Fintype.card I
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hp : 0 < d := by linarith
  let bad (j : I) := {ω | n*B*radius α d n < |∑ i, (Y j i ω-y j)|}
  have hw (j : I) : μ.real (bad j) ≤ α/d := pairTail (hind j) (hm j) hB (hb j) (hy j) hn hd ha
  have hu : μ.real (⋃ j, bad j) ≤ α := by
    apply (measureReal_iUnion_fintype_le _).trans
    apply (sum_le_sum (fun j _ => hw j)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    change d*(α/d) ≤ α
    field_simp
    exact le_rfl
  refine le_trans (measureReal_mono ?_) hu
  rintro ω ⟨j,hj⟩
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  by_contra! hbad
  have hz : |∑ i, (Y j i ω-y j)| ≤ n*B*radius α d n := le_of_not_gt hbad
  have he : |(∑ i, Y j i ω)/(n*h)-y j/h| ≤ B/h*radius α d n := by
    rw [show (∑ i, Y j i ω)/(n*h)-y j/h = (∑ i, (Y j i ω-y j))/(n*h) by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp]
    rw [abs_div,abs_of_pos (mul_pos hn hh)]
    refine (div_le_div_of_nonneg_right hz (by positivity)).trans_eq ?_
    field_simp
  exact hj.not_ge ((abs_sub_le _ (y j/h) _).trans (by linarith [hJ j]))

theorem pairBias {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x e : E} {f : E → ℝ} {A : ℝ → E →L[ℝ] ℝ}
    (hh : 0 < h) (he : ‖e‖ = 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt f (A t) (x+t • h • e))
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ‖A t-A 0‖ ≤ L*‖t • h • e‖) :
    |(f (x+h • e)-f x)/h - A 0 e| ≤ L*h/2 := by
  have hz := smooth hd hl
  rw [map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hh,he,mul_one] at hz
  rw [show (f (x+h • e)-f x)/h - A 0 e =
       (f (x+h • e)-f x-h*A 0 e)/h by field_simp,abs_div,abs_of_pos hh,div_le_iff₀ hh]
  linarith

end RenewableSelfRevision.HistoricalGradientAudit
