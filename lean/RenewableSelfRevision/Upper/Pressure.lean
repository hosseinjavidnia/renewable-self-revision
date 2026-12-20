import RenewableSelfRevision.Upper.Bridge

/-! The pressure formula and the upper bound with all four limits ordered.
The price is fixed while taking the capacity limit and is arbitrary thereafter. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ))
    (L : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)

def survival (m : κ → ℝ) (T : ℝ) :=
  (Wiener.window (X.comp L) T).real (Wiener.translate T m ⁻¹' Wiener.reflectedEvent T G 0)

theorem pressure_identity {T : ℝ} (ht : 0 ≤ T) (hc : IsClosed G) :
    fullMass X G L g T = Real.exp (T * (Wiener.energy L g:ℝ) / 2) *
      survival X G L (X (Wiener.drift L g)) T := by
  rw [full_eq X G L g ht hc]
  exact Wiener.weighted_reflection L X ht g hc 0

theorem drift_survival_pos (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hc : IsClosed G)
    {γ : ℝ} (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) {T : ℝ} (ht : 0 ≤ T) :
    0 < survival X G L (X (Wiener.drift L g)) T := by
  have hp := full_pos X G L g hd hn hc hγ hg ht
  rw [pressure_identity X G L g ht hc] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

theorem drift_loss_limit (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hc : IsClosed G)
    {γ : ℝ} (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    Tendsto (fun T => -Real.log (survival X G L (X (Wiener.drift L g)) T) / T)
      atTop (𝓝 ((Wiener.energy L g:ℝ)/2 - fullPressure X G L g)) := by
  refine Tendsto.congr' ?_ (tendsto_const_nhds.sub (full_limit X G L g hd hn hc hγ hg))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [pressure_identity X G L g ht.le hc, Real.log_mul (Real.exp_pos _).ne'
      (drift_survival_pos X G L g hd hn hc hγ hg ht.le).ne',Real.log_exp]
  field_simp
  ring

end RenewableSelfRevision.Upper

namespace RenewableSelfRevision.Upper
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {κ S A E : Type*} [Fintype S] [Fintype A] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Q : Law S A) (o : S) (Y : S → A → E)
    (X : E →L[ℝ] (κ → ℝ)) (g : E →L[ℝ] ℝ) (G : Set (κ → ℝ))

def BlockInclusion (F : ℝ → ℝ → S → List A → Prop) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    GoodBlocks Q o Y (relaxed T G X) δ F

theorem pressure_upper {p : S → List A → ℝ} {F : ℝ → ℝ → S → List A → Prop}
    {base C K D r : ℝ} (hp : Factor Q p F base C K) (hm : Current Q Y g F D)
    (hy : Q.center o (Q.row Y) = 0)
    (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hc : IsClosed G)
    {γ : ℝ} (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G)
    (hi : BlockInclusion Q o Y X G F)
    (hr : fullPressure X G (Q.driver o (Q.correct o Y)) g < r) :
    Ordered p F base r := by
  have hu := (full_limit X G _ g hd hn hc hγ hg).eventually_lt_const hr
  obtain ⟨T,ht,hT⟩ := (hu.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨δ,hδ,hi'⟩ := hi T hT
  have hm' := (Real.log_lt_iff_lt_exp (full_pos X G _ g hd hn hc hγ hg hT.le)).mp
    ((div_lt_iff₀ hT).mp ht)
  rw [full_eq _ _ _ _ hT.le hc,mul_comm r T] at hm'
  exact reflected_upper Q o Y X g G hp hm hy hT hc ⟨_,hg⟩ hδ hi' hm'

end RenewableSelfRevision.Upper
