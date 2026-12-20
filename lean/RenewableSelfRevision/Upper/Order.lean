import RenewableSelfRevision.Upper.Finite

/-! Taking time first, tolerance second and capacity third. Strict
exponential upper bounds remain meaningful when a mass vanishes. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov Markov.Law Filter Topology MeasureTheory
open scoped Classical

theorem horizon_tendsto {T : ℝ} (ht : 0 < T) :
    Tendsto (fun B : ℝ => (horizon T B:ℝ) / B^2) atTop (𝓝 T) := by
  have hd : Tendsto (fun B : ℝ => T - 1 / B^2) atTop (𝓝 T) := by
    simpa using (tendsto_const_nhds (x:=T)).sub
      ((tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).const_div_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
    rw [le_div_iff₀ (by positivity : 0 < B^2),sub_mul,div_mul_cancel₀ _ (by positivity)]
    unfold horizon
    linarith [Nat.lt_floor_add_one (B^2*T)]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
    rw [div_le_iff₀ (by positivity : 0 < B^2),mul_comm]
    exact Nat.floor_le (by positivity)

theorem horizon_positive {T : ℝ} (ht : 0 < T) :
    ∀ᶠ B in atTop, 0 < horizon T B := by
  have h := (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).atTop_mul_const ht
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with B hb
  exact Nat.floor_pos.mpr hb

theorem exponent_margin {T m r : ℝ} (ht : 0 < T) (hu : m < Real.exp (T*r)) :
    ∃ q < r, ∃ d > m, ∀ᶠ B in atTop,
      d < Real.exp ((horizon T B:ℝ)*(q/B^2)) := by
  have he : ∀ᶠ q in 𝓝[<] r, m < Real.exp (T*q) :=
    eventually_nhdsWithin_of_eventually_nhds
      (((continuous_const.mul continuous_id).rexp.tendsto r).eventually_const_lt hu)
  obtain ⟨q,hq,hq'⟩ := (he.and eventually_mem_nhdsWithin).exists
  obtain ⟨d,hd,hd'⟩ := exists_between hq
  refine ⟨q,hq',d,hd,?_⟩
  have h := ((horizon_tendsto ht).mul_const q).rexp.eventually_const_lt hd'
  filter_upwards [h] with B hb
  rwa [← mul_div_assoc,mul_div_right_comm]

theorem remove_costs {a b : ℝ} (h : a < b) (C L : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop,
      n * (a + C * ε) + L < (n:ℝ) * b := by
  have he : ∀ᶠ ε in 𝓝 (0:ℝ), a + C*ε < b :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).eventually_lt_const
      (by simpa using h)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he] with ε hε
  have hn := (tendsto_natCast_atTop_atTop.const_div_atTop L).eventually_lt_const
    (sub_pos.mpr hε)
  filter_upwards [hn,eventually_gt_atTop (0:ℕ)] with n hl hp
  have hn' := (div_lt_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hp)).mp hl
  linarith

variable {S A E : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  {T : ℝ} (g : E →L[ℝ] ℝ)
  (G : Set (ℝ × C(Time T,E))) (δ : ℝ → ℝ)

def GoodBlocks (F : ℝ → ℝ → S → List A → Prop) : Prop :=
  ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i u v w, v.length = horizon T B →
    Q.admissible i (u++v++w) → F B ε i (u++v++w) →
      (δ B, Q.scaledPath (Q.correct o Y) (Q.last i u) T B v) ∈ G

def Ordered (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop)
    (base r : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i,
    mass p i (F B ε i) n ≤ Real.exp (n * (base + r/B^2))

omit [MeasurableSpace E] [BorelSpace E] in
theorem block_price (ht : 0 ≤ T) (B : ℝ) (i : S) :
    Q.expect (horizon T B) i
        (pay (score Q (Q.correct o Y) g B) i
          (fun v => (δ B, Q.scaledPath (Q.correct o Y) i T B v) ∈ G)) =
      ∫ w, weight ht g G (δ B,w)
        ∂(Q.sequenceLaw (T:=T) (Q.correct o Y) i B : Measure C(Time T,E)) := by
  rw [sequenceLaw,distribution_integral]
  refine Q.expect_congr fun v hv _ => ?_
  by_cases h : (δ B, Q.scaledPath (Q.correct o Y) i T B v) ∈ G
  · rw [pay,if_pos h,weight,Set.indicator_of_mem h]
    simp only [Wiener.terminalWeight,Wiener.lastTime,Q.full_endpoint _ _ ht B hv,
      score,map_smul,smul_eq_mul]
  · simp [pay,weight,h]

theorem closed_upper {p : S → List A → ℝ} {F : ℝ → ℝ → S → List A → Prop}
    {base C K D r : ℝ} (hp : Factor Q p F base C K) (hm : Current Q Y g F D)
    (hy : Q.center o (Q.row Y) = 0) (ht : 0 < T) (hG : IsClosed G)
    (hd : Tendsto δ atTop (𝓝 0)) (hi : GoodBlocks Q o Y G δ F)
    (hu : (∫ w, weight ht.le g G (0,w)
      ∂Wiener.window (Q.driver o (Q.correct o Y)) T) < Real.exp (T*r)) :
    Ordered p F base r := by
  obtain ⟨q,hq,m,hmu,hmb⟩ := exponent_margin ht hu
  have h := weighted_upper Q o _ ht.le g G (Q.correct_centered o hy) hG hd hmu
  unfold Ordered
  filter_upwards [hmb,h,horizon_positive ht,hi,eventually_gt_atTop (0:ℝ)]
    with B hB hb hn hinc hpB
  let H (i : S) (v : List A) := (δ B,Q.scaledPath (Q.correct o Y) i T B v) ∈ G
  have hblock (i : S) :
      Q.expect (horizon T B) i (pay (score Q (Q.correct o Y) g B) i (H i)) ≤
        Real.exp ((horizon T B:ℝ)*(q/B^2)) := by
    unfold H
    rw [block_price Q o Y g G δ ht.le]
    exact ((hb i).trans hB).le
  obtain ⟨L,hL⟩ := finite_upper Q o Y g hp hm hpB hn H hblock hinc
  have lt : base + q/B^2 < base + r/B^2 :=
    add_lt_add_left (div_lt_div_of_pos_right hq (show 0 < B^2 by positivity)) _
  filter_upwards [remove_costs lt (C+B⁻¹*D) L,eventually_mem_nhdsWithin] with ε hε he
  filter_upwards [hε] with n hl i
  exact (hL ε he n i).trans (Real.exp_le_exp.mpr hl.le)

end RenewableSelfRevision.Upper
