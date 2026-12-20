import RenewableSelfRevision.WitnessAudit.Edges
import RenewableSelfRevision.WitnessAudit.Clocks
noncomputable section
namespace RenewableSelfRevision.WitnessAudit
open MeasureTheory Set Real
open scoped Classical
variable {r : Rates} {a b : ℝ} {M n i j : ℕ}

namespace Rates

def maxLive (r : Rates) (m N : ℕ) (u : ℝ) :=
  r.a + r.b*N + (r.k*N + ((m*(m-1):ℕ):ℝ)*r.g + m*r.d + r.s + r.c) + r.w + u

theorem upper_live {m links sites N start inst charge : ℕ} {u y : ℝ}
    (hn : n ≤ N) (hl : links ≤ m*(m-1)) (hi : sites ≤ m)
    (hu : y ≤ 1) (hx : start ≤ 1) (hs : inst ≤ 1) (hc : charge ≤ 1) (hr : 0 ≤ u) :
    r.hazard n links sites y start inst charge ≤ r.maxLive m N u ∧
    r.a + r.b*n + y*u ≤ r.maxLive m N u := by
  have hb := r.hb.le
  have hg := r.hg.le
  have hd := r.hd
  have hk := r.hk.le
  have hs' := r.hs.le
  have hc' := r.hc.le
  have hw := r.hw.le
  unfold maxLive hazard
  constructor
  · apply le_trans _ (le_add_of_nonneg_right hr)
    conv_rhs =>
      rw [←one_mul (r.k),← one_mul (r.s),←one_mul (r.c)]
    apply add_le_add_right
    apply add_le_add
    · gcongr
    refine le_trans (mul_le_of_le_one_left (by positivity) hu) ?_
    gcongr <;> norm_cast
  have hd' : y*u ≤ u := mul_le_of_le_one_left hr hu
  apply add_le_add _ hd'
  have hb' : r.b*n ≤ r.b*N := by gcongr
  exact le_trans (add_le_add_left hb' _) (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right hw))

end Rates

/-- Count a bound unit until export. A released unit changes this split but never
increases the total inventory. -/
theorem inventory (h : i+j+M = n) : i ≤ n ∧ j ≤ n := by omega

/-- Every finite prefix of a localized path uses at most the finite number of
available marks from its primitive clocks, even at a putative accumulation time. -/
theorem finite_marks {J : Type*} [Fintype J] (N : J → ℝ → ℕ)
    (U : J → ℝ) (P : ℕ → Prop) (A : ℕ → J → ℝ)
    (hN : ∀ j, Monotone (N j))
    (cap : ∀ k, P k → ∀ j, A k j ≤ U j)
    (used : ∀ k, P k → k ≤ ∑ j, N j (A k j)) :
    ∃ B, ∀ k, P k → k ≤ B := by
  refine ⟨∑ j, N j (U j),fun k hk => (used k hk).trans ?_⟩
  exact Finset.sum_le_sum fun j _ => hN j (cap k hk j)

variable {S : Type} [Fintype S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → S → S → Prop} {p : ℝ}

theorem averaged (h : Graph.Edges E μ p) (hm : 1 < Fintype.card S) (hu : p ≤ 1)
    (hl : 4*log (Fintype.card S)/Fintype.card S ≤ p)
    (s : S) (f : Ω → ℝ) (hi : Integrable f μ) (hn : ∀ w, 0 ≤ f w)
    (hb : 0 ≤ b) (hs : ∀ w, (∀ t, Relation.ReflTransGen (E w) s t) → b ≤ f w) :
    (1-2/((Fintype.card S:ℝ)-1))*b ≤ ∫ w, f w ∂μ := by
  haveI := h.indep.isProbabilityMeasure
  refine le_trans (mul_le_mul_of_nonneg_right (h.high hm hu hl) hb) ?_
  have he (A : Finset S) : MeasurableSet (Graph.closed E A) := by
    rw [Graph.noexit]
    exact .iInter fun t => .iInter fun _ => h.meas t
  have hm' : MeasurableSet (Graph.bad E) :=
    .iUnion fun _ => .iUnion fun _ => .iUnion fun _ => .iUnion fun _ =>
      (he _).union (he _)
  rw [←smul_eq_mul,←setIntegral_const,←integral_indicator hm'.compl]
  refine integral_mono ((integrable_const _).indicator hm'.compl) hi ?_
  intro w
  by_cases hw : w ∈ (Graph.bad E)ᶜ
  · rw [indicator_of_mem hw]
    exact hs w (Graph.connected hw s)
  rw [indicator_of_notMem hw]
  exact hn w
end RenewableSelfRevision.WitnessAudit
