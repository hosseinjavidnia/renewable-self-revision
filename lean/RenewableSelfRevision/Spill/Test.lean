import RenewableSelfRevision.Spill.Vector
noncomputable section
namespace RenewableSelfRevision.Spill
open Markov Markov.Law Coefficient Lower Upper Filter Topology MeasureTheory Real
open scoped Classical InnerProductSpace
variable {κ ι S A E : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (service : ℝ → S → List A → Prop)
  (L : κ → S → A → List ℝ) (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) {D : Set (ι → ℝ)}
  {γ : ℝ} {e : ℝ → ℝ}
variable (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Joint.Geometry D γ)
    (hr : Joint.Readiness Q service L R D e)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)

def centeredMark (B : ℝ) (i : S) (w : List A) :=
  (B/w.length) • P (Q.accumulated Y i w)

def mismatch (hd : Joint.Geometry D γ) (B : ℝ) (i : S) (w : List A) :=
  centeredMark Q Y P B i w + projected (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) P hd

include hy he hL hd hr in
theorem marks {δ : ℝ} (hδ : 0 < δ) :
    rare Q service (fun B i w => δ ≤ ‖mismatch Q o Y ℓ P hd B i w‖) := by
  apply vector Q service _ _ hδ
  intro z a ha
  have hh (B : ℝ) (i : S) (w : List A) :
      ⟪z,mismatch Q o Y ℓ P hd B i w⟫_ℝ =
      reading Q Y (priceMap P z) B i w - centerAt Q o Y ℓ hd (priceMap P z) := by
    rw [mismatch,inner_add_right,centerAt,priced,sub_neg_eq_add,real_inner_comm z
      (projected ..),centeredMark,real_inner_smul_right,reading,div_mul_eq_mul_div]
    rfl
  simp only [hh]
  exact concentrate Q o Y service L R ℓ hy hL he hd hr _ ha

def misses (hd : Joint.Geometry D γ) (δ : ℝ) (B : ℝ) (i : S) (w : List A) : Prop :=
  δ ≤ ‖mismatch Q o Y ℓ P hd B i w‖ ∨
    ∃ j, δ ≤ |scaled Q R j B i w - spill (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) hd j|

include hy he hL hd hr in
theorem joint_test {δ : ℝ} (hδ : 0 < δ) :
    rare Q service (misses Q o Y R ℓ P hd δ) := by
  have hf := marks Q o Y service L R ℓ hy hL he hd hr P hδ
  exact both Q service hf (finite_union Q service hf _
    (fun j => measurement Q o Y service L R ℓ hy hL he hd hr j hδ))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [Fintype ι] in
theorem extra_cost (D : Set (ι → ℝ)) :
    Joint.cost Q o Y P ℓ D - Joint.cost Q o Y (0:E →L[ℝ] ℝ) ℓ D =
      extra (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) P := by
  rw [Joint.cost,Joint.cost,zero_price,sub_neg_eq_add,add_comm]
  rfl

include hd in
theorem no_cost :
    Joint.cost Q o Y P ℓ D = Joint.cost Q o Y (0:E →L[ℝ] ℝ) ℓ D ↔
      projected (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) P hd = 0 := by
  rw [←sub_eq_zero,extra_cost]
  exact (criterion _ _ _ _ hd).2

end RenewableSelfRevision.Spill
