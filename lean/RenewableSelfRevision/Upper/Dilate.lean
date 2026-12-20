import RenewableSelfRevision.Upper.Pressure

/-! Positive spatial dilation of the region and its matching time change. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov.Law MeasureTheory Coefficient Filter Topology
open scoped NNReal
variable {κ E : Type*} {b T : ℝ} (hb : 0 < b)

/-- Preimage under division by b, equal to the direct dilation when b is positive. -/
def dilate (b : ℝ) (G : Set (κ → ℝ)) : Set (κ → ℝ) :=
  {x | b⁻¹ • x ∈ G}

include hb in
theorem dilate_image (G : Set (κ → ℝ)) : dilate b G = (fun x => b • x) '' G := by
  ext x
  constructor
  · intro hx
    exact ⟨_,hx,smul_inv_smul₀ hb.ne' x⟩
  · rintro ⟨y,hy,rfl⟩
    exact (show b⁻¹ • b • y ∈ G by rw [inv_smul_smul₀ hb.ne']; exact hy)

include hb in
theorem dilate_down {G : Set (κ → ℝ)} (hd : Downward G) : Downward (dilate b G) := by
  intro x hx y hy le
  exact hd _ hx _ (fun j => mul_nonneg (inv_pos.mpr hb).le (hy j))
    (fun j => mul_le_mul_of_nonneg_left (le j) (inv_pos.mpr hb).le)

include hb in
theorem dilate_nonneg {G : Set (κ → ℝ)} (hn : ∀ y ∈ G, 0 ≤ y) :
    ∀ x ∈ dilate b G, 0 ≤ x := by
  rw [dilate_image hb]
  rintro _ ⟨y,hy,rfl⟩ j
  exact mul_nonneg hb.le (hn y hy j)

theorem dilate_closed {G : Set (κ → ℝ)} (hc : IsClosed G) : IsClosed (dilate b G) :=
  hc.preimage (continuous_const.smul continuous_id)

include hb in
theorem reflected_div {B C : Set ℝ} (hB : BddBelow B) (hC : BddBelow C)
    (e : C = (fun r => b⁻¹*r) '' B) (a : ℝ) :
    reflected 0 (b⁻¹*a) C = b⁻¹ * reflected 0 a B := by
  obtain ⟨ha,h⟩ := reflected_bounds hB 0 a
  obtain ⟨hc,h'⟩ := reflected_bounds hC 0 (b⁻¹*a)
  simp only [zero_add] at ha hc
  apply le_antisymm
  · rw [reflected_le_iff hC,zero_add]
    refine ⟨mul_le_mul_of_nonneg_left ha (inv_pos.mpr hb).le,?_⟩
    rw [e]
    rintro _ ⟨r,hr,rfl⟩
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h r hr) (inv_pos.mpr hb).le
  · rw [inv_mul_le_iff₀ hb,reflected_le_iff hB,zero_add]
    refine ⟨(inv_mul_le_iff₀ hb).mp hc,fun r hr => ?_⟩
    rw [← inv_mul_le_iff₀ hb,mul_sub]
    exact h' _ (by rw [e]; exact ⟨r,hr,rfl⟩)

def stretch (b : ℝ) (t : Time T) : Time (b^2*T) :=
  ⟨b^2*t.val,mul_nonneg (sq_nonneg _) t.property.1,
    mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg _)⟩

include hb in
theorem stretch_surj : Function.Surjective (stretch (T:=T) b) := by
  intro t
  have hp : 0 < b^2 := sq_pos_of_pos hb
  refine ⟨⟨t.val/b^2,div_nonneg t.property.1 hp.le,(div_le_iff₀ hp).mpr
    (t.property.2.trans_eq (mul_comm _ _))⟩,Subtype.ext ?_⟩
  exact mul_div_cancel₀ _ hp.ne'

include hb in
theorem stretch_order (s t : Time T) : stretch b s ≤ stretch b t ↔ s ≤ t :=
  mul_le_mul_iff_right₀ (sq_pos_of_pos hb)

variable [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : E →L[ℝ] (κ → ℝ))

def shrink (b : ℝ) (w : C(ℝ≥0,E)) :=
  Wiener.amplify b⁻¹ (Wiener.speed ⟨b^2,sq_nonneg b⟩ w)

def reading (w : C(ℝ≥0,E)) (t : Time T) :=
  Wiener.project X T (Wiener.restrictPath T w) t

theorem read_shrink (w : C(ℝ≥0,E)) (t : Time T) (j : κ) :
    reading X (shrink b w) t j = b⁻¹ * reading X w (stretch b t) j := by
  simp only [reading,shrink,Wiener.project,Wiener.restrictPath,Wiener.amplify,
    Wiener.speed,ContinuousMap.coe_mk,map_smul,Pi.smul_apply,smul_eq_mul]
  rfl

include hb in
theorem reflection_shrink (w : C(ℝ≥0,E)) (t : Time T) :
    Wiener.reflectionAt 0 (Wiener.project X T (Wiener.restrictPath T (shrink b w))) t =
      b⁻¹ • Wiener.reflectionAt 0
        (Wiener.project X (b^2*T) (Wiener.restrictPath (b^2*T) w)) (stretch b t) := by
  funext j
  have e : Set.range (fun s : Set.Iic t => reading X (shrink b w) s.val j) =
      (fun r => b⁻¹*r) '' Set.range (fun s : Set.Iic (stretch b t) => reading X w s.val j) := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨_,⟨⟨stretch b s.val,(stretch_order hb _ _).mpr s.property⟩,rfl⟩,
        (read_shrink X w s.val j).symm⟩
    · rintro ⟨_,⟨⟨s,hs⟩,rfl⟩,rfl⟩
      obtain ⟨u,rfl⟩ := stretch_surj hb s
      exact ⟨⟨u,(stretch_order hb _ _).mp hs⟩,read_shrink X w u j⟩
  change reflected 0 (reading X (shrink b w) t j) _ = b⁻¹ * reflected 0 (reading X w _ j) _
  rw [read_shrink]
  exact reflected_div hb (Wiener.prefix_bounded ..) (Wiener.prefix_bounded ..) e _

include hb in
theorem event_shrink (w : C(ℝ≥0,E)) (G : Set (κ → ℝ)) :
    Wiener.restrictPath T (shrink b w) ∈ Wiener.project X T ⁻¹' Wiener.reflectedEvent T G 0 ↔
      Wiener.restrictPath (b^2*T) w ∈
        Wiener.project X (b^2*T) ⁻¹' Wiener.reflectedEvent (b^2*T) (dilate b G) 0 := by
  constructor
  · intro h t
    obtain ⟨s,rfl⟩ := stretch_surj hb t
    have e := h s
    rw [reflection_shrink hb] at e
    exact e
  · intro h t
    rw [reflection_shrink hb]
    exact h (stretch b t)

theorem weight_shrink (g : E →L[ℝ] ℝ) (ht : 0 ≤ T) (w : C(ℝ≥0,E)) (hb : 0 < b) :
    Wiener.terminalWeight ht (b • g) (Wiener.restrictPath T (shrink b w)) =
      Wiener.terminalWeight (mul_nonneg (sq_nonneg b) ht) g (Wiener.restrictPath (b^2*T) w) := by
  simp only [Wiener.terminalWeight,Wiener.restrictPath,shrink,Wiener.amplify,Wiener.speed,
    ContinuousMap.coe_mk,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,
    inv_mul_cancel_left₀ hb.ne']
  rfl

end RenewableSelfRevision.Upper
