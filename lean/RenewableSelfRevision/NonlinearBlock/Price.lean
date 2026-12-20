import RenewableSelfRevision.NonlinearBlock.Mass
import RenewableSelfRevision.NonlinearBlock.Inner
import RenewableSelfRevision.Nonlinear.Formula

/-! The closing segment costs a fixed amount in log mass and a term
linear in the norm of the price. Use a fixed part of the prefix to pay
for both, and the rest for the pressure. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

open Real

theorem duration {c M m p r : ℝ} (hc : 0 < c) (hM : 0 < M) (hm : 0 < m)
    (hr : r < p) (L R : ℝ) (hL : 0 ≤ L) :
    ∃ T q : ℝ, 0 < T ∧ 0 < q ∧ (T+1)*r < log (q/2) ∧
      ∀ z l u : ℝ, 0 ≤ z → l ≤ L*z → p ≤ u → m*z-R ≤ u →
      q * exp (z/2) ≤ c * exp (-(l*M)) * exp (T*u) := by
  let D := (L*M+1)/m
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨T,ht,ht'⟩ := (((tendsto_id.atTop_mul_const (sub_pos.mpr hr)).eventually
    (eventually_gt_atTop (r-log c+log 2+D*p+D*R))).and (eventually_gt_atTop D)).exists
  refine ⟨T,c*exp ((T-D)*p-D*R),hd.trans ht',by positivity,?_,?_⟩
  · rw [log_div (by positivity) (by norm_num),log_mul hc.ne' (exp_pos _).ne',log_exp]
    change r-log c+log 2+D*p+D*R < T*(p-r) at ht
    linarith
  intro z l u hz hl hp hu
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hc.le
  have hs : D*m = L*M+1 := div_mul_cancel₀ _ hm.ne'
  linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht'.le),
    mul_le_mul_of_nonneg_left hu hd.le,mul_le_mul_of_nonneg_right hl hM.le,
    congrArg (· * z) hs]

omit [Fintype κ] in
theorem contracted {a : ℝ} (ha : 0 < a) (hg : Joint.Geometry G γ) :
    Domain (Upper.dilate a G) := by
  refine ⟨?_,Upper.dilate_down ha hg.down,_,mul_pos ha hg.pos,?_⟩
  · rw [Upper.dilate_image ha]
    exact hg.compact.image (continuous_const.smul continuous_id)
  · rw [Upper.dilate_image ha]
    exact ⟨_,hg.box,rfl⟩

variable [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] (L : (ι → ℝ) →L[ℝ] E)
  {a : ℝ} (hb : LipschitzWith K b) (hu : Nonlinear.Nonexpansive b)
  (hg : Joint.Geometry G γ) (ha : 0 < a) (ha' : a < 1)
  (hd : 0 < d) (hs : 4*d ≤ (1-a)*γ) (ht : 0 ≤ T)
  (hr : Function.Surjective (X.comp L))

include hb hu hg ha ha' hd hs hr in
theorem priced (ho : Nonlinear.Ordered b) {p r m : ℝ} (hm : 0 < m) (hp : r < p)
    (J R : ℝ) (hJ : 0 ≤ J) :
    ∃ T q : ℝ, ∃ ht : 0 < T, 0 < q ∧ (T+1)*r < log (q/2) ∧
      ∀ (z s : ℝ) (g : E →L[ℝ] ℝ), 0 ≤ z → ‖g‖ ≤ J*z →
      p ≤ pressure L X b (Upper.dilate a G) g + s →
      m*z-R ≤ pressure L X b (Upper.dilate a G) g + s →
      q * exp (z/2) ≤ value X L b G (add_nonneg ht.le zero_le_one) d g * exp (T*s) := by
  obtain ⟨c,M,hc,hM,h⟩ := compare X L hb hu hg ha ha' hd hs hr
  obtain ⟨T,q,ht,hq,hq',hl⟩ := duration hc hM hm hp J R hJ
  refine ⟨T,q,ht,hq,hq',fun z s g hz hj ha1 ha2 => ?_⟩
  have he := hl _ _ _ hz hj ha1 ha2
  rw [mul_add,exp_add,← mul_assoc] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left (pressure_bound L X hr hb ho (contracted ha hg) g ht)
    (by positivity)).trans (h T ht.le g)

end RenewableSelfRevision.NonlinearBlock
