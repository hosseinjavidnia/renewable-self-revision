import RenewableSelfRevision.Coefficient.Equality
import RenewableSelfRevision.Service.Box

/-! A direct interval proof without the joint minimax exchange.
First handle arbitrary starts, even those with zero survival probability. -/
noncomputable section
namespace RenewableSelfRevision.Centered
open Filter Set MeasureTheory Wiener Coefficient LogConcave Service
open scoped NNReal Topology Classical
variable {ι E I F V : Type*} [Fintype I] [Fintype F] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
    {G : Set (I ⊕ F → ℝ)} {T ε : ℝ} {x y : I → ℝ}

def mid (x y : I → ℝ) := (1/2:ℝ) • x + (1/2:ℝ) • y

omit [Fintype I] in
theorem raise_mid (x y : I → ℝ) (ε : ℝ) :
    mid (raiseStart ε x) (raiseStart ε y) = raiseStart ε (mid x y) := by
  ext i
  simp only [mid,raiseStart,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem center_lower (hT : 0 ≤ T) (hG : Convex ℝ G) (hd : Downward G)
    (hn : ∀ g ∈ G, 0 ≤ g) (hc : IsClosed G) (hz : 0 ∈ G)
    (hx : x ∈ startDomain G) (hy : y ∈ startDomain G)
    (he : 0 < ε) {a : ℝ} (ha : 0 < a)
    (hu : a ≤ enlargedMass R Z L G T ε x) (hv : a ≤ enlargedMass R Z L G T ε y) :
    a ≤ enlargedMass R Z L G T ε (mid x y) := by
  have hp : ∀ z ∈ raiseStart ε '' startDomain G, 0 < sectionMass R Z L (enlarged G ε) T z := by
    rintro _ ⟨z,hz',rfl⟩
    exact sectionMass_pos R _ L (enlarged_down hd ε) (fun _ hx => hx.1) (enlarged_closed hc ε)
      he hT (enlarged_safe hn he.le hz')
  have h := wiener_log_concave R Z L hT (enlarged_convex hG hd ε) (enlarged_closed hc _)
    (enlarged_down hd _) (fun _ h => h.1) (enlarged_zero hz he.le)
    (raiseStart_convex (startDomain_convex hG) ε) hp
  have h1 := mem_image_of_mem (raiseStart ε) hx
  have h2 := mem_image_of_mem (raiseStart ε) hy
  have h3 := h.2 h1 h2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  have h4 := hp _ (h.1 h1 h2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num))
  change 0 < sectionMass R Z L _ _ (mid _ _) at h4
  rw [enlargedMass,← raise_mid]
  apply (Real.log_le_log_iff ha h4).mp
  unfold enlargedMass at hu hv
  simp only [smul_eq_mul] at h3
  exact le_trans (by linarith [Real.log_le_log ha hu,Real.log_le_log ha hv]) h3

theorem center_closed (hT : 0 ≤ T) (hG : Convex ℝ G) (hd : Downward G)
    (hn : ∀ g ∈ G, 0 ≤ g) (hc : IsClosed G) (hz : 0 ∈ G)
    (heq : sectionMass R Z L G T x = sectionMass R Z L G T y) :
    sectionMass R Z L G T x ≤ sectionMass R Z L G T (mid x y) := by
  rcases le_or_gt (sectionMass R Z L G T x) 0 with ha|ha
  · exact ha.trans (sectionMass_nonneg ..)
  have hx := mem_startDomain_of_pos R Z L hT ha
  have hy := mem_startDomain_of_pos R Z L hT (ha.trans_eq heq)
  let e (n : ℕ) := 1 / (n+1 : ℝ)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have hanti : Antitone e := by
    intro m n h
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right (by exact_mod_cast h) _)
  have hl : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply ge_of_tendsto (enlargedMass_limit R Z L hd hn hc (fun n => (he n).le) hanti hl)
  refine .of_forall fun n => center_lower R Z L hT hG hd hn hc hz hx hy (he n) ha ?_ ?_
  · have h := enlargedMass_mono R Z L (T:=T) (y:=x) hd hc (he n).le
    have h0 : enlargedMass R Z L G T 0 x = sectionMass R Z L G T x := by
      unfold enlargedMass sectionMass
      rw [← enlargedEvent_zero R hn]
      rfl
    exact h0.symm.le.trans h
  · have h := enlargedMass_mono R Z L (T:=T) (y:=y) hd hc (he n).le
    have h0 : enlargedMass R Z L G T 0 y = sectionMass R Z L G T y := by
      unfold enlargedMass sectionMass
      rw [← enlargedEvent_zero R hn]
      rfl
    exact heq.le.trans (h0.symm.le.trans h)

end RenewableSelfRevision.Centered
