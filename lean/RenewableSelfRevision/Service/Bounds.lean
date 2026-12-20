import RenewableSelfRevision.Service.Uniform

/-! Symmetric estimates with one constant for all starting modes and
integer horizons, including zero. The inner and outer tests can have
different vanishing relative errors. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov Markov.Law MeasureTheory Coefficient Lower Filter Topology
open scoped Classical

variable {S A κ ι E : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ)
  (P : ℝ → S → List A → Prop) {e f : ℝ → ℝ} {r δ : ℝ}

theorem uniform_upper_outer
    (hy : Q.center o (Q.row Y) = 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (htest : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → P B i w →
      ∃ x, 0 ≤ x ∧ Q.endpoints R (inRegion (box ι) ((1+f B)*B)) x i w)
    (hf : Tendsto f atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ f B)
    (hr : -chi (ContinuousLinearMap.pi ℓ) (lawMap Q o Y) < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
      Q.probability n i (P B i) ≤ C * Real.exp (n*(r/B^2)) := by
  rcases le_total r 0 with h | h
  · have hd := box_geometry (κ:=ι)
    obtain ⟨η,hl,hh⟩ := Q.outer_inclusion o Y R ℓ (F:=fun B _ => P B)
      hd.cap hd.down hd.nn he hf hn (htest.mono fun _ hw _ _ => hw)
    exact uniform_upper Q o Y (ContinuousLinearMap.pi ℓ) P hy (fun T _ => ⟨η,hl,hh T⟩) h hr
  · refine ⟨1,le_rfl,Eventually.of_forall fun B n i => ?_⟩
    rw [one_mul]
    refine le_trans ?_ (Real.one_le_exp_iff.mpr (by positivity))
    rw [← Q.expect_const n i 1]
    refine Q.expect_mono fun w _ => ?_
    split <;> simp

def Uniform (χ δ : ℝ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
    C⁻¹ * Real.exp (-(χ+δ)*n/B^2) ≤ Q.probability n i (P B i) ∧
    Q.probability n i (P B i) ≤ C * Real.exp (-(χ-δ)*n/B^2)

theorem uniform_inner_outer
    (hy : Q.center o (Q.row Y) = 0) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hinner : ∀ᶠ B in atTop, sufficient Q Y L (0 : E →L[ℝ] ℝ) R (box ι)
      (fun B _ => P B) B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (houter : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → P B i w →
      ∃ x, 0 ≤ x ∧ Q.endpoints R (inRegion (box ι) ((1+f B)*B)) x i w)
    (hf : Tendsto f atTop (𝓝 0)) (hn' : ∀ᶠ B in atTop, 0 ≤ f B)
    (hδ : 0 < δ) :
    Uniform Q P (chi (ContinuousLinearMap.pi ℓ) (lawMap Q o Y)) δ := by
  let χ := chi (ContinuousLinearMap.pi ℓ) (lawMap Q o Y)
  obtain ⟨c,hc,hl⟩ := uniform_lower_inner Q o Y L R ℓ P hy hL he hinner he' hn
    (show -(χ+δ) < -χ by linarith)
  obtain ⟨D,hD,hu⟩ := uniform_upper_outer Q o Y R ℓ P hy he houter hf hn'
    (show -χ < -(χ-δ) by linarith)
  have hlo : (max D c⁻¹)⁻¹ ≤ c := by
    simpa using one_div_le_one_div_of_le (inv_pos.mpr hc) (le_max_right D c⁻¹)
  refine ⟨max D c⁻¹,hD.trans (le_max_left ..),?_⟩
  filter_upwards [hl,hu] with B hlB huB n i
  constructor
  · refine le_trans ?_ (hlB n i)
    rw [mul_comm (-(χ+δ)),mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le
  · refine le_trans (huB n i) ?_
    rw [mul_comm (-(χ-δ)),mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le

theorem uniform
    (hy : Q.center o (Q.row Y) = 0) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hinner : ∀ᶠ B in atTop, sufficient Q Y L (0 : E →L[ℝ] ℝ) R (box ι)
      (fun B _ => P B) B B)
    (houter : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → P B i w →
      ∃ x, 0 ≤ x ∧ Q.endpoints R (inRegion (box ι) B) x i w)
    (hδ : 0 < δ) :
    Uniform Q P (chi (ContinuousLinearMap.pi ℓ) (lawMap Q o Y)) δ :=
  uniform_inner_outer Q o Y L R ℓ P hy hL he (e:=fun _ => 0) (f:=fun _ => 0)
    (by simpa only [sub_zero,one_mul] using hinner)
    tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    (by simpa only [add_zero,one_mul] using houter)
    tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hδ

end RenewableSelfRevision.Service
