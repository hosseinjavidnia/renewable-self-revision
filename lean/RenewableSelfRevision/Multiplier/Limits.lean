import RenewableSelfRevision.Multiplier.Covariance

/-!
# Symmetric-current interval limits

These are the two ordered rate limits at the original physical weights
and any finite tilt, with the coefficient expressed in local covariances.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Markov Markov.Law Coefficient Lower Joint Upper Service Wiener Filter Topology Real
open scoped Classical InnerProductSpace

def coefficient (v q : ℝ) := v/2 * K q

theorem coefficient_strict {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (coefficient v) (Set.Icc 0 1) :=
  fun _ h _ h' he => mul_lt_mul_of_pos_left (K_strictMono h h' he) (half_pos hv)

theorem coefficient_continuous (v : ℝ) : ContinuousOn (coefficient v) (Set.Icc 0 1) :=
  continuousOn_const.mul K_continuous

theorem coefficient_zero (v : ℝ) : coefficient v 0 = π^2*v/8 := by
  rw [coefficient,K_zero]; ring

theorem coefficient_one (v : ℝ) : coefficient v 1 = π^2*v/2 := by
  rw [coefficient,K_one]; ring

variable {S A Z E V κ : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype Z] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law Z A) (o : Z) (Y : Z → A → E) (P : E →L[ℝ] V)
  (M : Perron.Block S A) (f : Z → S) (J : S → A → V) (t : V →L[ℝ] ℝ) (r : V)
  (service : ℝ → Z → List A → Prop) (size : V → ℝ)
  (L : κ → Z → A → List ℝ) (R : Unit → Z → A → List ℝ)
  (ℓ : Unit → E →L[ℝ] ℝ) {k : ℝ} {e : ℝ → ℝ}

def Limits (p : Z → List A → ℝ) (F : ℝ → ℝ → Z → List A → Prop)
    (b χ : ℝ) (j : ℝ → Z) : Prop :=
  let d := fun B => b - (gammaSup p F (j B) B).toReal
  0 < χ ∧
  (∀ᶠ B in atTop, ∀ i, finiteRate (gammaSup p F i B) ∧ finiteRate (gammaInf p F i B)) ∧
  Tendsto (fun B => B^2*d B) atTop (𝓝 χ) ∧
  Tendsto (fun B => B^2*(b-(gammaInf p F (j B) B).toReal)) atTop (𝓝 χ) ∧
  (∀ᶠ B in atTop, 0 < d B) ∧ Tendsto (fun B => d (2*B)/d B) atTop (𝓝 (1/4))

theorem vector_limits
    (hl : lift Q Y P M f J t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hg : Gauge size k) (hr : Readiness Q service L R (box Unit) e)
    (hc : circulating Q R) (j : ℝ → Z) :
    Limits (physical M f) (counted Q Y P service size) (basePrice M J t r)
      (coefficient (lawVariance Q o Y ℓ) (lawFraction Q o Y ℓ P)) j := by
  rw [coefficient,← scalar_cost Q o Y ℓ P (variance_positive Q o Y ℓ R he hc)]
  exact Joint.inverse_square Q o Y P M f J t r service size L R ℓ (box Unit)
    hl hy hL he box_geometry hg hr hc j

theorem inverse_limits
    (hl : lift Q Y P M f J t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hg : Gauge size k) (hr : Readiness Q service L R (box Unit) e)
    (hc : circulating Q R) (j : ℝ → Z) :
    Limits (physical M f) (counted Q Y P service size) (basePrice M J t r)
      (coefficient (lawVariance Q o Y ℓ)
        (⟪lawVector Q o Y ℓ P,(lawGram Q o Y P).symm (lawVector Q o Y ℓ P)⟫_ℝ /
          lawVariance Q o Y ℓ)) j := by
  rw [← lawFraction_formula]
  exact vector_limits Q o Y P M f J t r service size L R ℓ hl hy hL he hg hr hc j

variable (H : E →L[ℝ] ℝ) (I : S → A → ℝ) (s u : ℝ)

theorem scalar_limits
    (hl : lift Q Y H M f I (s • ContinuousLinearMap.id ℝ ℝ) u)
    (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hr : Readiness Q service L R (box Unit) e)
    (hc : circulating Q R) (j : ℝ → Z) :
    Limits (physical M f) (counted Q Y H service (fun x : ℝ => |x|))
      (basePrice M I (s • ContinuousLinearMap.id ℝ ℝ) u)
      (coefficient (lawVariance Q o Y ℓ)
        (covariance Q o Y H (ℓ ()) ^ 2 /
          (lawVariance Q o Y ℓ * covariance Q o Y H H))) j := by
  have hg : Gauge (fun x : ℝ => |x|) 1 :=
    ⟨one_pos,fun x => by simp,fun x => by simp⟩
  rw [← scalar_lawFraction]
  exact vector_limits Q o Y H M f I _ u service _ L R ℓ hl hy hL he hg hr hc j

end RenewableSelfRevision.Multiplier
