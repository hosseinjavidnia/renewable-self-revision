import RenewableSelfRevision.Placement.TriangleLaw

/-! Actual measurement values from the unconstrained experiments.
The capacity limit is inside the duration limit, itself inside the
one-sided strip limit. -/
noncomputable section
namespace RenewableSelfRevision.Placement
open Energy TraceFace Real Triangle Triangle.Act Markov Coefficient Filter Topology
open scoped Classical RealInnerProductSpace
namespace Tri
attribute [local instance] actions
local instance : MeasurableSpace (List Act) := ⊤

def ground := wave.trial geometry

theorem minimal : Ground.Lowest (Trace.variance law () driver read) ground := by
  rw [variances]
  exact wave.lowest geometry (fun j => by unfold variance; norm_num)

theorem measured (i : Bool) : surface ground i = 3 :=
  (ground_state ground (by rw [← variances]; exact minimal)).2.2 i

theorem baseline : Joint.loss law () driver read region 0 = π^2/4 := by
  rw [Spectrum.unpriced law () driver read independent geometry minimal,variances]
  exact wave.cost_eq geometry

theorem no_residual (d : Bool) : Trace.remaining law () driver read (markMap d) = 0 := by
  apply LinearMap.ext
  intro z
  have he := Trace.residual_norm law () driver read (markMap d) independent z
  rw [mark_variance,Fintype.sum_bool,variances,cross,cross] at he
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [he]
  cases d <;> norm_num [variance] <;> ring

theorem price (d : Bool) (x : X) :
    Trace.transpose law () driver read (markMap d) x =
      if d then (x true - x false)/4 else (x true + x false)/4 := by
  have he := Trace.transpose_eval law () driver read (markMap d) x 1
  change (1:ℝ) * (Trace.transpose law () driver read (markMap d) x) = _ at he
  rw [one_mul,Fintype.sum_bool,cross,cross] at he
  rw [he]
  cases d <;> norm_num <;> ring

theorem ground_price (d : Bool) :
    Trace.transpose law () driver read (markMap d) (surface ground) =
      if d then 0 else 3/2 := by
  rw [price,measured,measured]
  cases d <;> norm_num

theorem zero_faces (f : Trial region) :
    Trace.transpose law () driver read (markMap false) (surface f) ∈
      Multiplier.support (Trace.remaining law () driver read (markMap false)) ↔
      ∀ i, surface f i = 0 := by
  rw [price,no_residual]
  change ((surface f true + surface f false)/4) ∈ LinearMap.range (Multiplier.gram _) ↔ _
  have hn (i : Bool) : 0 ≤ surface f i := (coord i).face_nn (f.deriv i)
  constructor
  · rintro ⟨z,hz⟩ i
    simp [Multiplier.gram] at hz
    cases i <;> linarith [hn true,hn false]
  intro h
  simp [h]

theorem comparison :
    π^2/4 < Joint.cost law () driver (markMap false) read region ∧
    Joint.cost law () driver (markMap true) read region = π^2/4 := by
  have H (d : Bool) := Spectrum.boundary law () driver read independent geometry (markMap d) minimal
  have he (d : Bool) := (H d).2.1
  simp_rw [baseline,ground_price] at he
  refine ⟨lt_of_le_of_ne ?_ (fun h => ?_), (he true).mpr rfl⟩
  · rw [← baseline,Spectrum.unpriced law () driver read independent geometry minimal]
    exact Trace.baseline _ _ _ (H false).1 minimal
  · simpa using (he false).mp h.symm

theorem midpoint (i : Bool) :
    Tendsto (fun ε => limUnder atTop
      (Spectrum.midpointReading law () driver read region i ε)/ε)
      (𝓝[>] (0:ℝ)) (𝓝 3) := by
  rw [← measured i]
  exact (Spectrum.boundary law () driver read independent geometry (markMap false) minimal).2.2 i

def payment (i : Bool) (_ : Unit) (a : Act) := [use a i]
def nonePaid (_ : Empty) (_ : Unit) (_ : Act) : List ℝ := []

def reading := Spectrum.preparedReading law () payment nonePaid region
  (TraceWalk.exactGuard law () payment region)

theorem prepared (i : Bool) :
    Tendsto (fun ε => limUnder atTop (fun t => limUnder atTop (reading i ε t))/ε)
      (𝓝[>] (0:ℝ)) (𝓝 3) := by
  rw [← measured i]
  exact Spectrum.reference law () driver read independent geometry () payment nonePaid i minimal
    (by intro j s a; simp [Markov.Law.net,payment,read,driver]) centered
    (fun j => isEmptyElim j) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    (TraceWalk.exact_prepared law () payment geometry)

end Tri

namespace Box
open Set
variable {ι S A E V : Type*} [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
  {a : ι → ℝ} {γ : ℝ} (h : Trace.Independent Q o Y ℓ) (hg : Joint.Geometry (Icc 0 a) γ)

local notation "v" => Trace.variance Q o Y ℓ
local notation "G" => Icc 0 a

include h hg
theorem cancellation :
    Joint.loss Q o Y ℓ G 0 = rate v a ∧
    (Joint.cost Q o Y P ℓ G = rate v a ↔
      Trace.transpose Q o Y ℓ P (fun i => 1/a i) = 0) ∧
    ∀ i, Tendsto (fun ε => limUnder atTop (Spectrum.midpointReading Q o Y ℓ G i ε)/ε)
      (𝓝[>] (0:ℝ)) (𝓝 (2/a i)) := by
  obtain ⟨g,hm⟩ := Spectrum.minimizer Q o Y ℓ h hg
  have H := Spectrum.boundary Q o Y ℓ h hg P hm
  obtain ⟨_,hc,hs⟩ := ground_state hg h.1 g hm
  have he := (Spectrum.unpriced Q o Y ℓ h hg hm).trans hc
  refine ⟨he,?_,fun i => by rw [← hs i]; exact H.2.2 i⟩
  have hh : surface g = (2:ℝ) • (fun i => 1/a i) := by
    funext i
    rw [hs,Pi.smul_apply,smul_eq_mul]
    ring
  rw [← he,H.2.1,hh,map_smul,smul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0)]

variable {κ : Type*} [Fintype κ] [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]
  (s : S) (L : ι → S → A → List ℝ) (R : κ → S → A → List ℝ)
  {e : ℝ → ℝ} {M : ℝ → (ι → ℝ) → List A → Prop} (i : ι)

theorem prepared (he : ∀ j i a, Law.net (L j) i a = ℓ j (Y i a))
    (hy : Q.center o (Q.row Y) = 0) (hR : ∀ j, Q.center o (Q.row (Law.net (R j))) < 0)
    (hd : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hp : TraceWalk.Prepared Q s L G M e) :
    Tendsto (fun ε => limUnder atTop (fun t =>
      limUnder atTop (Spectrum.preparedReading Q s L R G M i ε t))/ε)
      (𝓝[>] (0:ℝ)) (𝓝 (2/a i)) := by
  obtain ⟨g,hm⟩ := Spectrum.minimizer Q o Y ℓ h hg
  rw [← (ground_state hg h.1 g hm).2.2 i]
  exact Spectrum.reference Q o Y ℓ h hg s L R i hm he hy hR hd hn hp

end Box













end RenewableSelfRevision.Placement
