import RenewableSelfRevision.Spill.Regulator
import RenewableSelfRevision.Joint.Law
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

abbrev value (D : Set (ι → ℝ)) :=
  fullPressure (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem finite_tail (g : E →L[ℝ] ℝ) (c : ℝ)
    {B a : ℝ} (hb : 0 < B) {N : ℕ} (hn : 0 < N) (H : S → List A → Prop)
    (hblock : ∀ i, Q.expect N i (pay (score Q (Q.correct o Y) g B) i (H i))
      ≤ exp (N*(a/B^2)))
    (hinc : ∀ i u v w, v.length = N →
      Q.admissible i (u++v++w) → service B i (u++v++w) → H (Q.last i u) v) :
    ∃ K : ℝ, ∀ n i, mass Q.weightPath i (fun w => service B i w ∧
        (c/B)*w.length ≤ g (Q.accumulated Y i w)) n ≤ exp (n * ((a-c)/B^2) + K) := by
  let F := fun (_ : ℝ) (ε : ℝ) i w => service B i w ∧ (c/B)*ε*w.length ≤ g (Q.accumulated Y i w)
  have hp : Factor Q Q.weightPath F 0 0 0 := by
    intro b ε _ _ i w _
    simp
  have hm : Current Q Y g F (-(c/B)) := by
    intro b ε _ _ i w _ h
    simpa using h.2
  obtain ⟨K,hK⟩ := finite_upper Q o Y g hp hm hb hn H hblock
    (fun _ _ i u v w hw ha h => hinc i u v w hw ha h.1)
  have ha : 0+a/B^2+(0+B⁻¹*(-(c/B))) = (a-c)/B^2 := by
    field_simp
    ring
  exact ⟨K,by simpa only [ha,F,mul_one] using hK 1 one_pos⟩

include hy he hd hr in
omit [Fintype κ] in
theorem tail (g : E →L[ℝ] ℝ) (c : ℝ)
    {r : ℝ} (hv : value Q o Y ℓ D g < r) :
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i,
      mass Q.weightPath i (fun w => service B i w ∧
        (c/B)*w.length ≤ g (Q.accumulated Y i w)) n ≤ exp (n*((r-c)/B^2)) := by
  let X := ContinuousLinearMap.pi ℓ
  have hc := hd.compact.isClosed
  have hu := (full_limit X D _ g hd.down hd.nn hc hd.pos hd.box).eventually_lt_const hv
  obtain ⟨T,ht,hT⟩ := (hu.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨δ,hδ,hi⟩ := Q.outer_inclusion o Y R ℓ (F := fun B _ => service B)
    hd.cap hd.down hd.nn he hr.vanish hr.nonneg (hr.outer.mono (fun _ h _ _ => h))
  have hm := (log_lt_iff_lt_exp (full_pos X D _ g hd.down hd.nn hc hd.pos hd.box hT.le)).mp
    ((div_lt_iff₀ hT).mp ht)
  rw [full_eq _ _ _ _ hT.le hc,mul_comm r T,←zero_margin_integral _ _ _ _ _ hc ⟨_,hd.box⟩] at hm
  obtain ⟨q,hq,m,hmu,hmb⟩ := exponent_margin hT hm
  have h := weighted_upper Q o _ hT.le g (relaxed T D X) (Q.correct_centered o hy)
    (relaxed_closed X T D) hδ hmu
  filter_upwards [hmb,h,horizon_positive hT,hi T,eventually_gt_atTop (0:ℝ)]
    with B hB hb hn hinc hpB
  let H (i : S) (v : List A) :=
    (δ B,Q.scaledPath (Q.correct o Y) i T B v) ∈ relaxed T D X
  have hblock (i : S) :
      Q.expect (horizon T B) i (pay (score Q (Q.correct o Y) g B) i (H i)) ≤
        exp ((horizon T B:ℝ)*(q/B^2)) := by
    unfold H
    rw [block_price Q o Y g _ δ hT.le]
    exact ((hb i).trans hB).le
  obtain ⟨K,hK⟩ := finite_tail Q o Y service g c hpB hn H hblock (hinc 1 one_pos)
  have hl := div_lt_div_of_pos_right (sub_lt_sub_right hq c) (show 0 < B^2 by positivity)
  obtain ⟨ε,hε⟩ := (remove_costs hl 0 K).exists
  filter_upwards [hε] with n hh i
  simp only [zero_mul,add_zero] at hh
  exact (hK n i).trans (exp_le_exp.mpr hh.le)

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem zero_price (D : Set (ι → ℝ)) :
    Joint.threshold Q o Y ℓ (0:E →L[ℝ] ℝ) D = value Q o Y ℓ D 0 := by
  have hz (z : ℝ) : priceMap (0:E →L[ℝ] ℝ) z = 0 := by ext; simp [priceMap]
  simp [Joint.threshold,Joint.pressureAt,hz,value]

include hy he hL hd hr in
theorem denominator {r : ℝ} (hv : r < value Q o Y ℓ D 0) :
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i,
      exp (n*(r/B^2)) ≤ mass Q.weightPath i (service B i) n := by
  rw [←zero_price] at hv
  have hp : normalization Q Q.weightPath (fun B _ => service B) 0 0 0 := by
    intro b ε _ _ i w _
    simp
  have hh := Joint.lower_estimate Q o Y L R ℓ (0:E →L[ℝ] ℝ) hy hL he hd
    (hr.inner.mono (fun _ h _ _ i w ha _ => h i w ha)) hr.vanish hr.nonneg hp hv
  filter_upwards [hh] with B hB
  simpa only [zero_add] using hB.exists.choose_spec

end RenewableSelfRevision.Spill
