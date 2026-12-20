import RenewableSelfRevision.NonlinearBlock.Outer
import RenewableSelfRevision.Nonlinear.Strict

/-! A single driving chord returns every start in the box. The proof
first clips the drift argument, bounds the clipped solution, then removes
the clipping exactly. A fixed open tube suffices for all initial stocks. -/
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

def down (κ : Type*) (M : ℝ) : κ → ℝ := fun _ => -(M+1)

theorem chord (M : ℝ) (s : Wiener.Time 1) (j : κ) :
    center (Wiener.segment (down κ M)) s j = -s.val*(M+1) := by
  rw [Wiener.segment,window_diff]
  simp [Wiener.line,down,Real.coe_toNNReal _ s.property.1]
  ring

theorem increments (hb : Continuous b) {M : ℝ} (hM : ∀ y, ‖b y‖ ≤ M)
    (u : Nonlinear.Path κ 1) (s t : Wiener.Time 1) (h : s ≤ t) (j : κ) :
    integ b u t j - integ b u s j ≤ M*(t.val-s.val) := by
  have hh : ‖integ b u t - integ b u s‖ ≤ M*(t.val-s.val) := by
    rw [integ_diff hb _ s,add_sub_cancel_left]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=M) (fun _ _ => hM _)).trans (by rw [abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from h))])
  exact (le_abs_self _).trans ((norm_le_pi_norm _ j).trans hh)

theorem descent_bound (hb : LipschitzWith K b) {M : ℝ} (hM : ∀ y, ‖b y‖ ≤ M)
    (x : κ → ℝ) (t : Wiener.Time 1) (j : κ) :
    flow b x (Wiener.segment (down κ M)) t j ≤ max 0 (x j-t.val) := by
  let w := Wiener.segment (down κ M)
  let y := flow b x w
  rw [flow_eq _ _ hb]
  apply (reflect_le ..).mpr
  constructor
  · have hh := (norm_le_pi_norm _ j).trans
      (integ_bound hb.continuous (y:=y) (fun _ => hM _) t)
    have hl := (le_abs_self (integ b y t j)).trans hh
    change x j+(center w t j + integ b y t j) ≤ _
    rw [chord M t j]
    exact (show _ ≤ x j-t.val by linarith).trans (le_max_right ..)
  · intro s hs
    change center w t j + integ b y t j - (center w s j + integ b y s j) ≤ _
    rw [chord M t j,chord M s j]
    apply le_trans _ (le_max_left ..)
    linarith [increments hb.continuous hM y s t hs j,show s.val ≤ t.val from hs]

theorem descent (hb : LipschitzWith K b) :
    ∃ l : κ → ℝ, ∀ x : κ → ℝ, 0 ≤ x → (∀ j, x j ≤ 1) →
      (∀ s, flow b x (Wiener.segment l) s ≤ x) ∧
      flow b x (Wiener.segment l) (lastTime zero_le_one) = 0 := by
  let M := ‖b 0‖ + K*(1:ℝ)
  let c := b ∘ clip 1
  have hc : LipschitzWith (K*1) c := hb.comp (clip_lipschitz 1)
  have hM : ∀ y, ‖c y‖ ≤ M := fun y => local_drift hb (clip_bound zero_le_one y)
  refine ⟨down κ M,fun x hx hu => ?_⟩
  have hL (s : Wiener.Time 1) : flow c x (Wiener.segment (down κ M)) s ≤ x := fun j =>
    (descent_bound hc hM x s j).trans (max_le (hx j) (sub_le_self _ s.property.1))
  have he : flow c x (Wiener.segment (down κ M)) = flow b x (Wiener.segment (down κ M)) := by
    apply flow_change hc hb
    intro s
    have hh : ‖flow c x (Wiener.segment (down κ M)) s‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
        rw [Real.norm_eq_abs,abs_of_nonneg (flow_nonneg _ _ hc s j)]
        exact (hL s j).trans (hu j)
    exact congrArg b (clip_eq hh)
  rw [← he]
  exact ⟨hL,le_antisymm (fun j => (descent_bound hc hM x _ j).trans
    (max_le le_rfl (sub_nonpos.mpr (hu j)))) (flow_nonneg _ _ hc _)⟩

end RenewableSelfRevision.NonlinearBlock
