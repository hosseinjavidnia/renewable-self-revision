import RenewableSelfRevision.Service.Split
import RenewableSelfRevision.Service.Upper

/-! Uniform finite-time bounds on normalized service probabilities.
No choice of split or positivity of a covariance eigenvalue is assumed. -/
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
  (P : ℝ → S → List A → Prop) {e : ℝ → ℝ} {r : ℝ}

theorem chi_nonneg {J : Type*} [Fintype J] (X : E →L[ℝ] (ι → ℝ)) (Z : (J → ℝ) →L[ℝ] E) :
    0 ≤ chi X Z := by
  apply ge_of_tendsto (chi_limit X Z)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos
    (strict_pos X Z ht.le).le measureReal_le_one)) ht.le

theorem uniform_lower_inner
    (hy : Q.center o (Q.row Y) = 0) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (htest : ∀ᶠ B in atTop, sufficient Q Y L (0 : E →L[ℝ] ℝ) R (box ι)
      (fun B _ => P B) B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hr : r < -chi (ContinuousLinearMap.pi ℓ) (lawMap Q o Y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
      c * Real.exp (n*(r/B^2)) ≤ Q.probability n i (P B i) := by
  let f := Coefficient.partition ℓ (lawMap Q o Y) (0 : E →L[ℝ] ℝ)
  have hh : -chi (ContinuousLinearMap.pi ℓ) (lawMap Q o Y) =
      jointRate (ℓ ∘ f) (lawMap Q o Y) (0 : E →L[ℝ] ℝ) (reindex f (box ι)) :=
    (trivial_price (ContinuousLinearMap.pi ℓ) (lawMap Q o Y) (V:=ℝ)).symm.trans
      (jointRate_reindex ℓ (lawMap Q o Y) f (0 : E →L[ℝ] ℝ) (box ι))
  have hd := box_geometry (κ:=ι)
  have hr' := hr.le.trans (neg_nonpos.mpr (chi_nonneg _ _))
  rw [hh] at hr
  exact split_lower Q o Y L (R ∘ f) (ℓ ∘ f) (partition_split ..) hy hL
    (fun j => he (f j)) (reindex_convex f hd.convex) (reindex_down f hd.down)
    (reindex_box f hd.box) (reindex_cap f hd.cap) (reindex_nonneg f hd.nn) hd.pos
    (reindex_compact f hd.compact) (htest.mono (fun _ =>
      relabel_sufficient Q Y L (0 : E →L[ℝ] ℝ) R f)) he' hn hr hr'

theorem uniform_lower
    (hy : Q.center o (Q.row Y) = 0) (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (htest : ∀ᶠ B in atTop, sufficient Q Y L (0 : E →L[ℝ] ℝ) R (box ι)
      (fun B _ => P B) B B)
    (hr : r < -chi (ContinuousLinearMap.pi ℓ) (lawMap Q o Y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
      c * Real.exp (n*(r/B^2)) ≤ Q.probability n i (P B i) :=
  uniform_lower_inner Q o Y L R ℓ P hy hL he (e:=fun _ => 0)
    (by simpa only [sub_zero,one_mul] using htest)
    tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hr

end RenewableSelfRevision.Service
