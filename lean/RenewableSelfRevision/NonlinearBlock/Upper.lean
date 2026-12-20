import RenewableSelfRevision.NonlinearBlock.Outer
import RenewableSelfRevision.Lower.Offset

/-! A bound before removing the current tolerance is needed to test a
one-sided target at a prescribed, capacity-dependent tolerance. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Markov.Law Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (R : Book S A κ)
  (hb : LipschitzWith K b) (ho : Nonlinear.Ordered b)
  (hg : Domain G) (hn : ∀ x ∈ G, 0 ≤ x) (hR : Tracks Q o Y X R b)
  (hy : Q.center o (Q.row Y) = 0)
  (hs : Function.Surjective (X.comp (Lower.lawMap Q o Y)))
  (g : E →L[ℝ] ℝ)
  {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0))
  {p : S → List A → ℝ} {F : ℝ → ℝ → S → List A → Prop} {base C D L₀ r : ℝ}
  (hf : Upper.Factor Q p F base C L₀) (hm : Upper.Current Q Y g F D)
  (htest : ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w →
    F B ε i w → possible Q R G B (e B) i w)

local notation "L" => Lower.lawMap Q o Y

include hb hg
omit [Fintype S] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem window_eq (P : (ι → ℝ) →L[ℝ] E) (ht : 0 ≤ T) :
    (∫ w, Upper.weight ht g (outer X b G T) (0,w) ∂window P T) =
      mass P X b G g T := by
  rw [mass_eq P X ht,← integral_indicator
    ((live_closed hb hg.compact.isClosed T 0).preimage (project_continuous X T)).measurableSet]
  apply integral_congr_ae
  filter_upwards with w
  simp only [Upper.weight,indicator,mem_preimage,at_zero X hb]

include ho hn hR hy hs he hf hm htest

theorem finite_upper (hr : pressure L X b G g < r) :
    ∃ q < r, ∀ᶠ B in atTop, ∃ k : ℝ, ∀ ε : ℝ, 0 < ε → ∀ n i,
      Upper.mass p i (F B ε i) n ≤
      Real.exp (n * (base + q/B^2 + (C + B⁻¹*D)*ε) + k) := by
  obtain ⟨T,ht',ht⟩ := (((pressure_limit L X hs hb ho hg g).eventually_lt_const hr).and
    (eventually_gt_atTop (0:ℝ))).exists
  have huv : mass L X b G g T < Real.exp (T*r) :=
    (Real.log_lt_iff_lt_exp (mass_pos L X hs hb hg g ht.le)).mp
      (by rw [mul_comm]; exact (div_lt_iff₀ ht).mp ht')
  rw [← window_eq X hb hg g L ht.le] at huv
  obtain ⟨q,hq,m,hmu,hmb⟩ := Upper.exponent_margin ht huv
  obtain ⟨η,hη,hi⟩ := outer_inclusion Q o Y X R hb ho hg hn hR ht he
  have h := Upper.weighted_upper Q o _ ht.le g (outer X b G T) (Q.correct_centered o hy)
    (closed X hb hg.compact.isClosed) hη hmu
  refine ⟨q,hq,?_⟩
  filter_upwards [hmb,h,Upper.horizon_positive ht,hi,htest,eventually_gt_atTop (0:ℝ)]
    with B hB h' hN hinc htestB hpB
  let H := fun i v => (η B,Q.scaledPath (Q.correct o Y) i T B v) ∈ outer X b G T
  have hblock (i : S) :
      Q.expect (horizon T B) i (Upper.pay (Upper.score Q (Q.correct o Y) g B) i (H i)) ≤
        Real.exp ((horizon T B:ℝ)*(q/B^2)) := by
    unfold H
    rw [Upper.block_price Q o Y g _ η ht.le]
    exact ((h' i).trans hB).le
  refine Upper.finite_upper Q o Y g hf hm hpB hN H hblock ?_
  intro ε hε i u v w hw ha hF
  exact hinc _ _ hw (segment Q R u v w (htestB ε hε i _ ha hF))

theorem upper (hr : pressure L X b G g < r) : Upper.Ordered p F base r := by
  obtain ⟨q,hq,h⟩ := finite_upper Q o Y X R hb ho hg hn hR hy hs g he hf hm htest hr
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with B hB hp
  obtain ⟨k,hk⟩ := hB
  have lt : base + q/B^2 < base + r/B^2 :=
    add_lt_add_left (div_lt_div_of_pos_right hq (by positivity)) _
  filter_upwards [Upper.remove_costs lt (C+B⁻¹*D) k,eventually_mem_nhdsWithin] with ε hε he'
  filter_upwards [hε] with n hl i
  exact (hk ε he' n i).trans (Real.exp_le_exp.mpr hl.le)

end RenewableSelfRevision.NonlinearBlock
