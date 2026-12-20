import RenewableSelfRevision.JointLearning.Reversal
import RenewableSelfRevision.Predictor.Probe

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S]
open RenewableSelfRevision.Response
open RenewableSelfRevision.Learning
variable {u U p H L r q h t C : ℝ}

def flip (U u : ℝ) := U/(U+u)

theorem mark (hc : 0 < C) (hu : 0 < u) (hh : u < U) :
    (C*U/2)/(C*U/2+C*u/2) = flip U u ∧ flip U u ∈ Set.Ioo (1/2) 1 := by
  have hp := hu.trans hh
  have hs : 0 < U+u := by positivity
  unfold flip
  refine ⟨?_,(lt_div_iff₀ hs).mpr (by linarith),(div_lt_iff₀ hs).mpr (by linarith)⟩
  rw [←add_div,←mul_add]
  field_simp

theorem finite_cells {I X : Type*} [Finite I] {F : Filter X}
    {a b : X → ℝ} {w z : I → ℝ}
    (hU : Tendsto a F (𝓝 U)) (hu : Tendsto b F (𝓝 0)) (hp : 0 < U)
    (hw : ∀ i, 0 < w i) (h : p < 1) :
    ∀ᶠ x in F, ∀ i, p < flip (a x * w i) (b x * z i) := by
  apply Filter.eventually_all.mpr
  intro i
  have hn := mul_pos hp (hw i)
  have he : Tendsto (fun x => flip (a x*w i) (b x*z i)) F (𝓝 1) := by
    simpa [flip,hn.ne'] using (hU.mul_const (w i)).div
      ((hU.mul_const (w i)).add (hu.mul_const (z i))) (by simpa using hn.ne')
  exact he.eventually (lt_mem_nhds h)

theorem local_gain (hu : 0 < u) (hh : u < U) (hq : 0 < q)
    (hr : q < r) (hd : 0 < h) (ht : 0 < t) :
    let H := repair (r+q) h t
    let L := repair (r-q) h t
    let p := flip U u
    p*H + (1-p)*L - (p*L + (1-p)*H) = (2*p-1)*(H-L) ∧
    (2*p-1)*(H-L) = (U-u)/(U+u)*(H-L) ∧ 0 < (2*p-1)*(H-L) := by
  dsimp only
  have hp := (mark zero_lt_one hu hh).2.1
  have hs := hu.trans hh
  refine ⟨by ring,?_,mul_pos (by linarith)
    (sub_pos.mpr (repair_strict (sub_nonneg.mpr hr.le) hd.le ht (by linarith)))⟩
  unfold flip
  field_simp
  ring

def combo (p H L A B c : ℝ) := c*(p*A*H+(1-p)*B*L)
def promote (p H L A B : ℝ) := p*A*L+(1-p)*B*H
def stable (p H L A B D E c : ℝ) :=
  max (promote p H L A B) (promote p H L D E) < combo p H L A B c

theorem compare (p H L A B D E c : ℝ) (hc : 0 < C) :
    stable p H L A B D E c ↔
      C*promote p H L A B < C*combo p H L A B c ∧
      C*promote p H L D E < C*combo p H L A B c := by
  simp [stable,mul_lt_mul_iff_right₀ hc]

theorem limit_stable (hp : 1/2 < p) (hH : 0 < H) (hL : L < H) (hc : 0 < C) :
    stable p H L C 0 0 C 1 := by
  unfold stable promote combo
  simp only [mul_zero,zero_mul,zero_add,add_zero,one_mul,max_lt_iff]
  exact ⟨mul_lt_mul_of_pos_left hL (mul_pos (by linarith) hc),
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hc) hH⟩

theorem stable_near {X : Type*} {F : Filter X} {p' H' L' A' B' D' E' c' : X → ℝ}
    {A B D E c : ℝ} (hp : Tendsto p' F (𝓝 p)) (hh : Tendsto H' F (𝓝 H))
    (hl : Tendsto L' F (𝓝 L)) (ha : Tendsto A' F (𝓝 A)) (hb : Tendsto B' F (𝓝 B))
    (hd : Tendsto D' F (𝓝 D)) (he : Tendsto E' F (𝓝 E)) (hc : Tendsto c' F (𝓝 c))
    (hs : stable p H L A B D E c) :
    ∀ᶠ x in F, stable (p' x) (H' x) (L' x) (A' x) (B' x) (D' x) (E' x) (c' x) := by
  exact ((((hp.mul ha).mul hl).add (((hp.const_sub 1).mul hb).mul hh)).max
    (((hp.mul hd).mul hl).add (((hp.const_sub 1).mul he).mul hh))).eventually_lt
      (hc.mul (((hp.mul ha).mul hh).add (((hp.const_sub 1).mul hb).mul hl))) hs


def test (k b τ : ℝ) := flip (repair k b τ) (repair k⁻¹ b τ)

def base (k h t C : ℝ) :=
  repair k h t * repair k h t * exp (-(k⁻¹*t)) * C

theorem kinetic_near {τ b : ℝ} (hb : 0 < b) (hτ : 0 < τ) (hh : 0 < h) (ht : 0 < t)
    (hH : 0 < H) (hL : L < H) (hc : 0 < C) (hp : p < 1) :
    ∀ᶠ k : ℝ in atTop, 0 < k⁻¹ ∧ k⁻¹ < k ∧ p < test k b τ ∧
      let A := base k h t C * repair k h t
      let B := base k h t C * repair k⁻¹ h t
      stable (test k b τ) H L A B B A (exp (-(k⁻¹*τ))) := by
  have he (r s : ℝ) (hr : 0 < r) :
      Tendsto (fun k : ℝ => repair k⁻¹ r s) atTop (𝓝 0) := by
    simpa [repair_zero] using repair_tendsto
      (k:=0) (h:=r) (t:=s) tendsto_inv_atTop_zero tendsto_const_nhds tendsto_const_nhds
        (by simpa)
  have hz (u : ℝ) : Tendsto (fun k : ℝ => exp (-(k⁻¹*u))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
      ((tendsto_inv_atTop_zero.mul_const u).neg)
  have hp' : Tendsto (fun k : ℝ => test k b τ) atTop (𝓝 1) := by
    have hm := repair_large hb.le hτ
    simpa [test,flip] using hm.div (hm.add (he b τ hb)) (by simp)
  have hl := repair_large hh.le ht
  have hr : Tendsto (fun k : ℝ => base k h t C) atTop (𝓝 C) := by
    simpa [base] using (((hl.mul hl).mul (hz t)).mul_const C)
  have ha : Tendsto (fun k : ℝ => base k h t C * repair k h t) atTop (𝓝 C) := by
    simpa using hr.mul hl
  have hd : Tendsto (fun k : ℝ => base k h t C * repair k⁻¹ h t) atTop (𝓝 0) := by
    simpa using hr.mul (he h t hh)
  filter_upwards [eventually_gt_atTop 1,hp'.eventually (lt_mem_nhds hp),
    stable_near hp' tendsto_const_nhds tendsto_const_nhds ha hd hd ha (hz τ)
      (limit_stable (by norm_num) hH hL hc)] with k hk h1 h2
  exact ⟨inv_pos.mpr (by linarith),(inv_lt_one_of_one_lt₀ hk).trans hk,h1,h2⟩


end RenewableSelfRevision.JointLearning
