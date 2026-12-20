import RenewableSelfRevision.Response.Bias
import RenewableSelfRevision.Learning.AFM
import RenewableSelfRevision.Learning.Gradient
import RenewableSelfRevision.Learning.Gate
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] {x d g : E} {r L ε γ : ℝ}

def FixedSlope (f : E → ℝ) (x d : E) (v L : ℝ) :=
  ∃ q : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s : ℝ => f (x+s • d)) (q t) t ∧ |q t-v| ≤ L*‖d‖^2*t

theorem FixedSlope.value {f : E → ℝ} {a : ℝ} (h : FixedSlope f x d a L) :
    |f (x+d) - f x - a| ≤ L*‖d‖^2/2 := by
  obtain ⟨q,hq⟩ := h
  have hh := integrate_bound (f:=fun s => f (x+s • d)-a*s) (g:=fun t => L*‖d‖^2*t^2/2)
    (df:=fun s => q s-a) (dg:=fun t => L*‖d‖^2*t) zero_le_one
    (fun s hs => (hq s hs).1.fun_sub (by simpa using (hasDerivAt_id' s).const_mul a))
    (fun t _ => by
      convert (((hasDerivAt_id' t).pow 2).const_mul (L*‖d‖^2)).div_const 2 using 1
      norm_num
      ring)
    (fun t ht => (hq t ht).2) (right_mem_Icc.mpr zero_le_one)
  simpa [sub_right_comm] using hh

theorem gradient_segment [CompleteSpace E] {f : E → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1,
      ∃ v, HasGradientAt f v (x+t • d) ∧ ‖v-g‖ ≤ L*‖(x+t • d)-x‖) :
    FixedSlope f x d ⟪g,d⟫ L := by
  refine ⟨fun t => deriv (fun s : ℝ => f (x+s • d)) t,fun t ht => ?_⟩
  obtain ⟨v,hv,he⟩ := h t ht
  have hd : HasDerivAt (fun s : ℝ => x+s • d) d t := by
    simpa using ((hasDerivAt_id' t).smul_const d).const_add x
  have hh : HasDerivAt (fun s : ℝ => f (x+s • d)) ⟪v,d⟫ t :=
    hv.hasFDerivAt.comp_hasDerivAt (f:=fun s => x+s • d) t hd
  dsimp only
  rw [hh.deriv,←inner_sub_left]
  refine ⟨hh,(abs_real_inner_le_norm ..).trans ?_⟩
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at he
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (by ring)

variable {J U : E →L[ℝ] EuclideanSpace ℝ I}

theorem projected_error (hu : ‖U-J‖ ≤ ε) (hd : ‖d‖ ≤ r) (i : I) :
    |U d i-J d i| ≤ ε*r := by
  have he : 0 ≤ ε := (norm_nonneg _).trans hu
  rw [←Real.norm_eq_abs]
  exact (PiLp.norm_apply_le ((U-J) d) i).trans
    (((U-J).le_opNorm d).trans (mul_le_mul hu hd (norm_nonneg _) he))

theorem component {f : I → E → ℝ} (u : I → ℝ) (i : I)
    (hu : ‖U-J‖ ≤ ε) (hd : ‖d‖ ≤ r) (hi : γ ≤ U d i)
    (hL : 0 ≤ L) (hf : FixedSlope (f i) x d (J d i) L) :
    γ-ε*r-L*r^2/2-(f i (x+d)-u i) ≤ u i-f i x := by
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hL
  linarith [(abs_le.mp hf.value).1,(abs_le.mp (projected_error hu hd i)).2]

omit [Fintype I] in
theorem certificate_iff (b : I → ℝ) :
    (∀ a : I → ℝ, (∀ i, b i ≤ a i) → ∀ i, 0 < a i) ↔ ∀ i, 0 < b i :=
  ⟨fun h => h b (fun _ => le_rfl),fun h _ he i => (h i).trans_le (he i)⟩

theorem gain_slack (p v s j k ε r γ L : ℝ) :
    let b := γ-ε*r-L*r^2/2-(v-p)
    p-s-b = (k-γ)+(j-k+ε*r)+(v-s-j+L*r^2/2) ∧
    (0 < p-s ↔ -b < (k-γ)+(j-k+ε*r)+(v-s-j+L*r^2/2)) := by
  dsimp
  exact ⟨by ring,by constructor <;> intro h <;> linarith⟩

theorem paid_joint {A P : E →L[ℝ] E} (hA : Projector A) (hP : Projector P)
    (hPA : ∀ v, P (A v) = P v) {loss : E → ℝ} {l α t : ℝ}
    (hα : 0 < α) (hl : α*l ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hD : 0 < loss x - loss (x+(-α) • A g)) (hp : P g ≠ 0)
    (hc : lossControl loss x g l ((-α) • A g))
    (hv : lossControl loss x g l (t • P ((-α) • A g))) (hd' : d = t • P ((-α) • A g))
    {f : I → E → ℝ} (u : I → ℝ)
    (hu : ‖U-J‖ ≤ ε) (hd : ‖d‖ ≤ r) (hi : ∀ i, γ ≤ U d i)
    (hL : 0 ≤ L) (hf : ∀ i, FixedSlope (f i) x d (J d i) L) :
    t*fraction A P g/3 ≤ (loss x-loss (x+d))/(loss x-loss (x+(-α) • A g)) ∧
      ∀ i, γ-ε*r-L*r^2/2-(f i (x+d)-u i) ≤ u i-f i x := by
  have hh := persistent_gain hA hP hPA hα hl ht le_rfl hD hp hc hv
  subst d
  exact ⟨hh.2.1.trans hh.1,fun i => component u i hu hd (hi i) hL (hf i)⟩



theorem scalar_transport {A P : E →L[ℝ] E} (hA : Projector A) (hP : Projector P)
    (hPA : ∀ v, P (A v) = P v) {loss : E → ℝ} {l α t : ℝ}
    (hα : 0 < α) (hl : α*l ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hD : 0 < loss x - loss (x+(-α) • A g)) (hp : P g ≠ 0)
    (hc : lossControl loss x g l ((-α) • A g))
    (hv : lossControl loss x g l (t • P ((-α) • A g))) (hd' : d = t • P ((-α) • A g))
    {b p q c : ℝ} (hb : |b-loss x| ≤ ε) (hw : |p-loss (x+d)| ≤ ε)
    (hu : |c-loss (x+(-α) • A g)| ≤ ε) :
    let D := loss x - loss (x+(-α) • A g)
    let B := t*fraction A P g/3*D-2*ε-(q-p)
    B ≤ b-q ∧ (2*ε < D → 0 ≤ B → 0 < b-c ∧ B/(D+2*ε) ≤ (b-q)/(b-c)) := by
  dsimp only
  have hh := persistent_gain hA hP hPA hα hl ht le_rfl hD hp hc hv
  subst d
  have he := (le_div_iff₀ hD).mp (hh.2.1.trans hh.1)
  exact ⟨actual_gain hb hw he,physical_ratio hb hw hu he⟩

theorem frozen_weight {w v f r : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |f i-v i| ≤ r i)
    (a : ℝ) :
    |(a+gradient w f)-(a+gradient w v)| ≤ ∑ i, w i*r i := by
  rw [add_sub_add_left_eq_sub]
  exact weighted_error w v f r hw h

theorem ratio_sign_check :
    ∃ B P C b p c q e a : ℝ, |b-B| ≤ e ∧ |p-P| ≤ e ∧ |c-C| ≤ e ∧
      0 < a ∧ a*(B-C) ≤ B-P ∧ 2*e < B-C ∧ 0 < b-c ∧
      (b-q)/(b-c) < (a*(B-C)-2*e-(q-p))/(B-C+2*e) := by
  exact ⟨3,2,0,2,3,1,3,1,1/3,by norm_num⟩

end RenewableSelfRevision.Response
