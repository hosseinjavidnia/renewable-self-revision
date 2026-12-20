import RenewableSelfRevision.NonlinearBlock.Assembly
import RenewableSelfRevision.NonlinearBlock.Upper
import RenewableSelfRevision.Joint.Law

/-! A common protected return event for all prices of a vector of marks. -/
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


omit [Fintype κ] in
theorem domain (hg : Joint.Geometry G γ) : Domain G :=
  ⟨hg.compact,hg.down,γ,hg.pos,hg.box⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)
  (hb : LipschitzWith K b) (ho : Nonlinear.Ordered b)
  (hu : Nonlinear.Nonexpansive b) (hg : Joint.Geometry G γ)
  {r : ℝ}
open Coefficient

include hb ho hu hg in
theorem vector [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] E)
    (hj : Function.Surjective (fun u => (X (L u),P (L u))))
    (hr : r < minRate L X b G (priceMap P)) :
    ∃ T q d : ℝ, ∃ ht : 0 < T, 0 < q ∧ 0 < d ∧ T*r < Real.log (q/2) ∧
      ∀ z, q * Real.exp (‖z‖/2) ≤ value X L b G ht.le d (priceMap P z) := by
  obtain ⟨hs,hp⟩ := joint_rank L X P hj
  obtain ⟨c,D,hc,_,he⟩ := coercive_uniform L X (priceMap P) hs hp hb ho (domain hg)
  have he' := (rate_tendsto L X (priceMap P) hs hp hb ho (domain hg)).eventually_const_lt hr
  obtain ⟨a,⟨⟨ha',ha''⟩,ha⟩,ha1⟩ :=
    ((((he.and he').and (lt_mem_nhds zero_lt_one)).filter_mono
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).and eventually_mem_nhdsWithin).exists
  have ha2 : a < 1 := ha1
  let d := (1-a)*γ/4
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr ha2) hg.pos) (by norm_num)
  let H := (priceMap P).toContinuousLinearMap
  obtain ⟨T,q,ht,hq,hqr,hh⟩ := priced X L hb hu hg ha ha2 hd
    (by unfold d; linarith) hs ho hc ha'' ‖H‖ (D+c) (norm_nonneg H)
  refine ⟨T+1,q,d,by positivity,hq,hd,hqr,fun z => ?_⟩
  have hz := (minimum L X (priceMap P) hs hp hb ho (contracted ha hg)).2 z
  have h := hh ‖z‖ 0 (priceMap P z) (norm_nonneg _) (H.le_opNorm z) (by simpa using hz)
    (by rw [add_zero]; exact le_trans (by nlinarith [mul_nonneg hc.le (sq_nonneg (‖z‖-1)), mul_nonneg hc.le (norm_nonneg z)]) (ha' z))
  rw [mul_zero,Real.exp_zero,mul_one] at h
  exact h

open Lower Reserve Markov.Law
variable (R : Book S A κ)
  (L : ι → S → A → List ℝ)
  {F : ℝ → ℝ → S → List A → Prop} {p : S → List A → ℝ}
  {base D₀ K₀ : ℝ}

include hb ho hu hg in
theorem lower
    (hj : Function.Surjective (fun u => (X (lawMap Q o Y u),P (lawMap Q o Y u))))
    (hR : Tracks Q o Y X R b) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (hp : normalization Q p F base D₀ K₀)
    (hf : ∀ d : ℝ, 0 < d → ∀ᶠ B in atTop, sufficient Q Y R L P G F B d)
    (hr : r < minRate (lawMap Q o Y) X b G (priceMap P)) :
    Upper.OrderedLower p F base r := by
  obtain ⟨T,q,d,ht,hq,hd,hr',hh⟩ := vector X P hb ho hu hg _ hj hr
  let W := returning X b G ht.le d
  refine assemble Q o Y R L P W ht hd hy hL hp (inner Q o Y X R hb hg hR ht hd)
    (hf _ (half_pos hd)) (op X ht.le) hq (fun x z => (hh z).trans_eq ?_) hr'
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ W
  · rw [indicator_of_mem hw,returnWeight,indicator_of_mem
      (show (x,w) ∈ lift W from hw)]
    rfl
  · rw [indicator_of_notMem hw,returnWeight,indicator_of_notMem
      (show (x,w) ∉ lift W from hw)]

end RenewableSelfRevision.NonlinearBlock
