import RenewableSelfRevision.Shortfall.Price
import RenewableSelfRevision.Lower.Transfer
import RenewableSelfRevision.RobinPass.Cuts

noncomputable section
namespace RenewableSelfRevision.Shortfall
open Coefficient Set Filter Topology
open scoped RealInnerProductSpace Classical
open Markov Markov.Law RobinPass MeasureTheory
variable {ℓ a δ B t m c r d μ : ℝ} {G : Set C(Time t,ℝ)}

def mass (G : Set C(Time t,ℝ)) (B : ℝ) (w : Lower.Letters Bool t B) :=
  if Q.scaledPath Y () t B w.val ∈ G then Q.weightPath () w.val else 0

def mark (t B m : ℝ) (w : Lower.Letters Bool t B) :=
  B⁻¹ * Q.accumulated Y () w.val + m

theorem mass_nn (G : Set C(Time t,ℝ)) (B : ℝ) (w : Lower.Letters Bool t B) :
    0 ≤ mass G B w := by
  unfold mass
  split
  · exact Q.weightPath_nn _ _
  · exact le_rfl

theorem row_upper : blockMass (mass G B) (mark t B m) 0 ≤ 1 := by
  simp only [blockMass,inner_zero_left,Real.exp_zero,mul_one]
  conv_rhs => rw [← Q.totalPath (horizon t B) (),← Finset.sum_attach]
  apply Finset.sum_le_sum
  intro i _
  unfold mass
  split
  · exact le_rfl
  · exact Q.weightPath_nn _ _

def lifted (G : Set C(Time t,ℝ)) : Set (Unit × C(Time t,ℝ)) := Prod.snd ⁻¹' G

def terminal (ht : 0 ≤ t) (m : ℝ) (w : C(Time t,ℝ)) := w (Wiener.lastTime ht) + m

theorem row_integral (ht : 0 ≤ t) (z : ℝ) :
    (∫ w, returnWeight (lifted G) (terminal ht m) () z w
      ∂(Q.sequenceLaw (T:=t) Y () B : Measure C(Time t,ℝ))) =
      blockMass (mass G B) (mark t B m) z := by
  rw [sequenceLaw,distribution_integral,Law.expect,← Finset.sum_attach,blockMass]
  apply Finset.sum_congr rfl
  intro w _
  have hw : w.val.length = horizon t B := (mem_histories ..).mp w.property
  have he := Q.full_endpoint Y () ht B hw
  by_cases hh : Q.scaledPath Y () t B w.val ∈ G <;>
    simp [returnWeight,lifted,indicator,mass,hh,mark,terminal,Wiener.lastTime,he]

theorem weight_identity (ht : 0 ≤ t) (m z : ℝ) (G : Set C(Time t,ℝ)) (x : Unit) :
    returnWeight (lifted G) (terminal ht m) x z =
    G.indicator (fun w => Real.exp (z*(w (Wiener.lastTime ht) + m))) := by
  funext w
  simp [returnWeight,lifted,indicator,terminal,mul_comm]

theorem integrable (ht : 0 ≤ t) (m z : ℝ) (hG : IsOpen G) (x : Unit) :
    Integrable (returnWeight (lifted G) (terminal ht m) x z) (Wiener.window L t) := by
  rw [weight_identity]
  have h := (Wiener.terminal_integrable L ht (price z)).mul_const (Real.exp (z*m))
  apply Integrable.indicator _ hG.measurableSet
  exact h.congr (Eventually.of_forall fun w => by
    change Real.exp (z*w (Wiener.lastTime ht))*_ = _
    rw [← Real.exp_add,← mul_add])



theorem transfer (ht : 0 < t) (hG : IsOpen G) {P : Set ℝ} (hP : IsCompact P)
    {b : ℝ} (hb : 0 ≤ b)
    (hret : ∀ z ∈ P, b < ∫ w, G.indicator
        (fun w => Real.exp (z*(w (Wiener.lastTime ht.le)+m))) w ∂(Wiener.window L t)) :
    ∀ᶠ B in atTop, ∀ z ∈ P, b < blockMass (mass G B) (mark t B m) z := by
  apply eventually_iff_seq_eventually.mpr
  intro u hu
  have he := compact_price_transfer
    (μ := Q.limitLaw (T := t) Y ()) (μn := fun n i => Q.sequenceLaw (T := t) Y i (u n))
    (fun i => (Q.row_invariance () i Y centered ht.le).comp hu)
    (show IsOpen (lifted G) from hG.preimage continuous_snd)
    (J := terminal ht.le m) (by unfold terminal; fun_prop)
    (fun x z => integrable ht.le m z hG x)
    (fun _ _ _ _ => Q.distribution_integrable ..) hP hb
    (fun x z hz => by rw [weight_identity]; exact hret z hz)
  filter_upwards [he] with n hn z hz
  rw [← row_integral ht.le]
  exact hn () () z hz

theorem finite_blocks (ht : 0 < t) (hc : 0 < c) (hG : IsOpen G)
    (hret : ∀ z : ℝ, 0 ≤ z →
      c * Real.exp (z/2) ≤ ∫ w, G.indicator
        (fun w => Real.exp (z*(w (Wiener.lastTime ht.le)+m))) w ∂(Wiener.window L t)) :
    ∀ᶠ B in atTop, ∃ μ : ℝ, 0 ≤ μ ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ k : ℕ in atTop, (c/2 * Real.exp (-η)) ^ k / 2 ≤
        repeatedMass (mass G B) (mark t B m) μ (k*η) k := by
  let R := 4/c
  have hR : 0 < R := by unfold R; positivity
  have hbar : 1 < c*Real.exp (R/2) := calc
    1 < 2+c := by linarith
    _ = c*(R/2+1) := by unfold R; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc.le
  have hl := transfer (m:=m) ht hG (isCompact_Icc (a:=(0:ℝ)) (b:=R))
    (b:=c/2) (by positivity) (by
      intro z hz
      have hh := Real.one_le_exp_iff.mpr (div_nonneg hz.1 (by norm_num : (0:ℝ) ≤ 2))
      exact lt_of_lt_of_le (by nlinarith) (hret z hz.1))
  have hr := transfer (m:=m) ht hG (isCompact_singleton (x:=R))
    (b:=1) zero_le_one (by
      intro z hz
      obtain rfl := mem_singleton_iff.mp hz
      exact hbar.trans_le (hret R hR.le))
  filter_upwards [hl,hr] with B he hb
  exact repeated_lower _ _ (mass_nn G B) hR (half_pos hc)
    (fun z hz => (he z hz).le) (row_upper.trans_lt (hb R rfl))

end RenewableSelfRevision.Shortfall

