import RenewableSelfRevision.Multiplier.Law

/-! A scalar lower threshold, with no upper bound on the realized current. -/
noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Coefficient Lower Filter Topology Real Reserve Service Multiplier
open scoped Classical InnerProductSpace
variable {S A Z E κ : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype Z] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law Z A) (o : Z) (Y : Z → A → E) (P : E →L[ℝ] ℝ)
  (M : Perron.Block S A) (f : Z → S) (J : S → A → ℝ) (t : ℝ →L[ℝ] ℝ) (r : ℝ)
  (service : ℝ → Z → List A → Prop)
  (L : κ → Z → A → List ℝ) (R : Unit → Z → A → List ℝ)
  (ℓ : Unit → E →L[ℝ] ℝ) {e : ℝ → ℝ}

def minimumRequest := counted Q Y P service (fun x => -x)

omit [Fintype Z] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem minimum_price {z : ℝ} (hz : 0 ≤ z) :
    Upper.Current Q Y (priceMap P z) (minimumRequest Q Y P service) z := by
  intro _ _ _ _ i w _ h
  rw [scalar_price]
  change _ ≤ z * P (Q.accumulated Y i w)
  linarith only [mul_le_mul_of_nonneg_left h.2 hz]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem minimum_factor (h : lift Q Y P M f J t r) (ht : 0 ≤ t 1) :
    ∃ c, Upper.Factor Q (physical M f) (minimumRequest Q Y P service)
      (basePrice M J t r) (t 1) c := by
  obtain ⟨U,_,hu⟩ := finite_bound (logVector M f J t)
  refine ⟨2*U,?_⟩
  intro B ε _ _ i w hw
  rw [path_weight Q Y P M f J t r h]
  apply mul_le_mul_of_nonneg_right _ (Q.weightPath_nn _ _)
  apply exp_le_exp.mpr
  have ht' (x : ℝ) : t x = x * t 1 := by
    simpa using t.map_smul x (1:ℝ)
  rw [ht' (P _)]
  linarith only [mul_le_mul_of_nonneg_right hw.2 ht,abs_le.mp (hu i),
    abs_le.mp (hu (Q.last i w))]

theorem minimum_bounds
    (hl : lift Q Y P M f J t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hr : Readiness Q service L R (box Unit) e) (hc : circulating Q R)
    (ht : 0 ≤ t 1) (hm : 0 ≤ covariance Q o Y P (ℓ ())) :
    Upper.Bounds (physical M f) (minimumRequest Q Y P service) (basePrice M J t r)
      (threshold Q o Y ℓ P (box Unit)) := by
  have hd := box_geometry (κ := Unit)
  have hv := variance_positive Q o Y ℓ R he hc
  refine ⟨fun i w => M.weight_nn _ _,tolerance Q Y P service (fun x => -x),fun p hp => ?_,fun p hp => ?_⟩
  · obtain ⟨z,hz,hz'⟩ := one_sided Q o Y ℓ P hv hm (neg_lt_neg hp)
    obtain ⟨c,hc'⟩ := minimum_factor Q Y P M f J t r service hl ht
    have test : ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w →
        minimumRequest Q Y P service B ε i w →
        ∃ x, 0 ≤ x ∧ Q.endpoints R (inRegion (box Unit) ((1+e B)*B)) x i w :=
      hr.outer.mono (fun _ h _ _ _ _ ha hf => h _ _ ha hf.1)
    obtain ⟨η,hl',hh⟩ := Q.outer_inclusion o Y R ℓ hd.cap hd.down hd.nn he
      hr.vanish hr.nonneg test
    exact Upper.pressure_upper Q o Y (ContinuousLinearMap.pi ℓ) (priceMap P z) (box Unit)
      hc' (minimum_price Q Y P service hz) hy hd.down hd.nn hd.compact.isClosed hd.pos hd.box
      (fun T _ => ⟨η,hl',hh T⟩) (neg_lt_neg_iff.mp hz')
  · have hg : Gauge (fun x : ℝ => ‖x‖) 1 :=
      ⟨one_pos,fun _ => le_rfl,fun x => by rw [one_mul]⟩
    have h := (bounds Q o Y P M f J t r service _ L R ℓ _ hl hy hL he hd hg hr).lower p hp
    filter_upwards [h] with B hB
    filter_upwards [hB] with ε hε
    filter_upwards [hε] with n hn i
    refine (hn i).trans (Finset.sum_le_sum fun w _ => ?_)
    split
    · next hw =>
      have hh : minimumRequest Q Y P service B ε i w :=
        ⟨hw.1,(neg_le_abs _).trans (by rw [← Real.norm_eq_abs]; exact hw.2)⟩
      rw [if_pos hh]
    · split
      · exact M.weight_nn _ _
      · exact le_rfl


theorem minimum_law
    (hl : lift Q Y P M f J t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hr : Readiness Q service L R (box Unit) e) (hc : circulating Q R)
    (ht : 0 ≤ t 1) (hm : 0 ≤ covariance Q o Y P (ℓ ())) (j : ℝ → Z) :
    let p := physical M f
    let F := minimumRequest Q Y P service
    let b := basePrice M J t r
    let χ := lawVariance Q o Y ℓ / 2 * K (lawFraction Q o Y ℓ P)
    let d := fun B => b - (Upper.gammaSup p F (j B) B).toReal
    0 < χ ∧
    (∀ᶠ B in atTop, ∀ i, Upper.finiteRate (Upper.gammaSup p F i B) ∧
      Upper.finiteRate (Upper.gammaInf p F i B)) ∧
    Tendsto (fun B => B^2*d B) atTop (𝓝 χ) ∧
    Tendsto (fun B => B^2*(b-(Upper.gammaInf p F (j B) B).toReal)) atTop (𝓝 χ) ∧
    (∀ᶠ B in atTop, 0 < d B) ∧
    Tendsto (fun B => d (2*B)/d B) atTop (𝓝 (1/4)) := by
  dsimp only
  rw [← scalar_cost Q o Y ℓ P (variance_positive Q o Y ℓ R he hc)]
  have h := minimum_bounds Q o Y P M f J t r service L R ℓ hl hy hL he hr hc ht hm
  have hs := strict Q o Y R ℓ P (box_geometry (κ := Unit)) he hc
  exact ⟨neg_pos.mpr hs,h.finite,(h.capacity j).1,(h.capacity j).2,h.doubling hs j⟩

end RenewableSelfRevision.Joint
