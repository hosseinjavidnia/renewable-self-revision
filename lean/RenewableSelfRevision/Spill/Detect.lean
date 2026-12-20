import RenewableSelfRevision.Spill.Test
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

omit [Fintype S] in
theorem impossible (i : S) :
    ¬ rare Q service (fun _ _ _ => True) := by
  rintro ⟨k,hk,h⟩
  obtain ⟨B,hB,hb⟩ := (h.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨n,hn,hp⟩ := (hB.and (eventually_gt_atTop (0:ℕ))).exists
  have ha : exp (n*(-k/B^2)) < 1 := exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg
    (by exact_mod_cast hp) (div_neg_of_neg_of_pos (by linarith) (by positivity)))
  have hh := (hn i).2
  simp only [and_true] at hh
  exact (not_lt.mpr hh) (mul_lt_of_lt_one_left (hn i).1 ha)

include hy he hL hd hr in
theorem identify (x : V) :
    (∀ δ : ℝ, 0 < δ → rare Q service
      (fun B i w => δ ≤ ‖centeredMark Q Y P B i w + x‖)) ↔
      x = projected (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) P hd := by
  let b := projected (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) P hd
  refine ⟨fun h => ?_,fun h δ hδ => ?_⟩
  · by_contra hn
    have hu : 0 < ‖x-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    apply impossible Q service o
    apply smaller Q service (both Q service (h _ (half_pos hu))
      (marks Q o Y service L R ℓ hy hL he hd hr P (half_pos hu)))
    filter_upwards with B
    filter_upwards with n i w _ _ _ _
    let v := centeredMark Q Y P B i w
    have ht := norm_sub_le (v+x) (v+b)
    rw [add_sub_add_left_eq_sub] at ht
    change ‖x-b‖/2 ≤ ‖v+x‖ ∨ ‖x-b‖/2 ≤ ‖v+b‖
    by_contra! hh
    linarith only [ht,hh.1,hh.2]
  rw [h]
  exact marks Q o Y service L R ℓ hy hL he hd hr P hδ

include hy he hL hd hr in
theorem operational :
    Joint.cost Q o Y P ℓ D = Joint.cost Q o Y (0:E →L[ℝ] ℝ) ℓ D ↔
      ∀ δ : ℝ, 0 < δ → rare Q service
        (fun B i w => δ ≤ ‖centeredMark Q Y P B i w‖) := by
  rw [no_cost Q o Y ℓ hd P,eq_comm]
  simpa only [add_zero] using (identify Q o Y service L R ℓ hy hL he hd hr P 0).symm

end RenewableSelfRevision.Spill
