import RenewableSelfRevision.Joint.Pressure
import RenewableSelfRevision.Upper.Scaling

/-! Scale and order laws after optimizing over the entire price space.
Neither attainment nor a compact price truncation is needed. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov Markov.Law MeasureTheory Coefficient Upper Joint Filter Topology
variable {ι κ E V : Type*} [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (X : E →L[ℝ] (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
  (H : E →L[ℝ] V) {G D : Set (κ → ℝ)} {γ η b : ℝ}

theorem pressure_mono (g : E →L[ℝ] ℝ) (hg : Geometry G γ) (hd : Geometry D η) (h : G ⊆ D) :
    fullPressure X G L g ≤ fullPressure X D L g := by
  refine le_of_tendsto_of_tendsto
    (full_limit X G L g hg.down hg.nn hg.compact.isClosed hg.pos hg.box)
    (full_limit X D L g hd.down hd.nn hd.compact.isClosed hd.pos hd.box) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  apply div_le_div_of_nonneg_right _ ht.le
  apply Real.log_le_log (full_pos X G L g hg.down hg.nn hg.compact.isClosed hg.pos hg.box ht.le)
  rw [full_eq X G L g ht.le hg.compact.isClosed,full_eq X D L g ht.le hd.compact.isClosed]
  exact setIntegral_mono_set (Wiener.terminal_integrable L ht.le g).integrableOn
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
    (Filter.Eventually.of_forall fun _ hw t => h (hw t))

theorem optimum_mono (hg : Geometry G γ) (hd : Geometry D η) (h : G ⊆ D) :
    (⨅ z, fullPressure X G L (priceMap H z)) ≤ ⨅ z, fullPressure X D L (priceMap H z) := by
  have hb := pressure_bddBelow (resources X) L (priceMap H) (region_down G hg.down)
    (region_nonneg G hg.nn) (region_closed G hg.compact.isClosed) hg.pos hg.box
  exact le_ciInf fun z => (ciInf_le hb z).trans (pressure_mono X L _ hg hd h)

theorem optimum_scale (hg : Geometry G γ) (hb : 0 < b) :
    (⨅ z, fullPressure X (dilate b G) L (priceMap H z)) =
      (⨅ z, fullPressure X G L (priceMap H z)) / b^2 := by
  have he (z : V) :
      fullPressure X (dilate b G) L (priceMap H z) =
        fullPressure X G L (priceMap H (b • z)) * (b^2)⁻¹ := by
    rw [pressure_scale hb X G L _ hg.down hg.nn hg.compact.isClosed hg.pos hg.box,
      map_smul,div_eq_mul_inv]
  have hs : Function.Surjective (fun z : V => b • z) :=
    fun z => ⟨b⁻¹ • z,smul_inv_smul₀ hb.ne' _⟩
  simp_rw [he]
  rw [div_eq_mul_inv,Real.iInf_mul_of_nonneg (by positivity)]
  exact hs.iInf_comp (fun z => fullPressure X G L (priceMap H z) * (b^2)⁻¹)

theorem optimum_sup (hg : Geometry G γ) :
    -(⨅ z, fullPressure X G L (priceMap H z)) =
      ⨆ z, -fullPressure X G L (priceMap H z) := by
  have hb := pressure_bddBelow (resources X) L (priceMap H) (region_down G hg.down)
    (region_nonneg G hg.nn) (region_closed G hg.compact.isClosed) hg.pos hg.box
  symm
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact fun z => neg_le_neg (ciInf_le hb z)
  · intro r hr
    obtain ⟨z,hz⟩ := (ciInf_lt_iff hb).mp (show (⨅ z, fullPressure X G L (priceMap H z)) < -r by linarith)
    change fullPressure X G L (priceMap H z) < -r at hz
    exact ⟨z,by linarith⟩

end RenewableSelfRevision.Service

namespace RenewableSelfRevision.Service
open Markov Markov.Law MeasureTheory Coefficient Upper Joint
variable {κ S A E V : Type*} [Fintype κ] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : κ → E →L[ℝ] ℝ) (H : E →L[ℝ] V)
  {G D : Set (κ → ℝ)} {γ η b : ℝ}

theorem threshold_mono (hg : Geometry G γ) (hd : Geometry D η) (h : G ⊆ D) :
    -threshold Q o Y ℓ H D ≤ -threshold Q o Y ℓ H G :=
  neg_le_neg (optimum_mono (ContinuousLinearMap.pi ℓ) (Lower.lawMap Q o Y) H hg hd h)

theorem threshold_scale (hg : Geometry G γ) (hb : 0 < b) :
    -threshold Q o Y ℓ H (dilate b G) = (-threshold Q o Y ℓ H G)/b^2 := by
  rw [neg_div]
  exact congrArg Neg.neg
    (optimum_scale (ContinuousLinearMap.pi ℓ) (Lower.lawMap Q o Y) H hg hb)

end RenewableSelfRevision.Service
