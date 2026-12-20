import RenewableSelfRevision.Recovery.Journey
import RenewableSelfRevision.Predictor.Terminal
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Region
open scoped Matrix.Norms.Operator

variable {X J A S : Type*} [TopologicalSpace X] {o : X}
    [Fintype S] [Fintype J]

/-- Terminal atoms after a fixed finite set of paid commands. The
time and generator of each separate physical phase can vary. -/
theorem phase {q : X → Matrix S S ℝ} {t : X → ℝ}
    (hq : ContinuousAt q o) (ht : ContinuousAt t o) (i j : S) :
    ContinuousAt (fun x => flow (q x) (t x) i j) o := by
  have he : ContinuousAt (fun x => flow (q x) (t x)) o :=
    (NormedSpace.exp_continuous (𝕂:=ℝ)).continuousAt.comp (ht.smul hq)
  exact ((continuous_apply j).continuousAt.comp
    (continuous_apply i).continuousAt).comp he

theorem service {q : X → Matrix S S ℝ} {t : X → ℝ} {r : X → ℝ}
    (hq : ContinuousAt q o) (ht : ContinuousAt t o) (hr : ContinuousAt r o)
    (i j : S) :
    ContinuousAt (fun x => flow (q x) (t x) i j * exp (-(r x * t x))) o :=
  (phase hq ht _ _).mul (Real.continuous_exp.continuousAt.comp (hr.mul ht).neg)

def mass (p : X → J → S → ℝ) (x : X) (w : S) := ∏ j, p x j w
def value (p : X → J → S → ℝ) (E : Set S) (pay : X → S → ℝ) (x : X) :=
  ∑ w, if w ∈ E then mass p x w * pay x w else 0
def given (p : X → J → S → ℝ) (E : Set S) (pay : X → S → ℝ) (x : X) :=
  value p E pay x / value p E 1 x

variable {p : X → J → S → ℝ} {E : Set S} {pay : X → S → ℝ}

theorem finite_value (hp : ∀ j s, ContinuousAt (fun x => p x j s) o)
    (hv : ∀ s, ContinuousAt (fun x => pay x s) o) :
    ContinuousAt (value p E pay) o := by
  unfold ContinuousAt value
  refine tendsto_finset_sum _ (fun w _ => ?_)
  by_cases h : w ∈ E
  · simp only [h,if_true]
    exact (tendsto_finset_prod _ (fun j _ => hp j w)).mul (hv w)
  simp only [h,if_false]
  exact tendsto_const_nhds

theorem conditional (hp : ∀ j s, ContinuousAt (fun x => p x j s) o)
    (hv : ∀ s, ContinuousAt (fun x => pay x s) o)
    (he : 0 < value p E 1 o) :
    ContinuousAt (given p E pay) o :=
  (finite_value hp hv).div (finite_value hp (fun _ => continuousAt_const)) he.ne'

theorem uniform [Finite A] {f g : X → A → ℝ}
    (hf : ∀ a, ContinuousAt (fun x => f x a) o)
    (hg : ∀ a, ContinuousAt (fun x => g x a) o)
    (h : ∀ a, f o a < g o a) :
    ∃ U : Set X, IsOpen U ∧ o ∈ U ∧ ∀ x ∈ U, ∀ a, f x a < g x a := by
  have hh : ∀ᶠ x in 𝓝 o, ∀ a, f x a < g x a :=
    eventually_all.mpr fun a => (hf a).eventually_lt (hg a) (h a)
  obtain ⟨U,hu,hU,ho⟩ := mem_nhds_iff.mp hh
  exact ⟨U,hU,ho,fun _ h => hu h⟩

theorem simultaneous [Finite A] (cell : A → Set S)
    (v : X → A → S → ℝ) (l u : X → A → ℝ)
    (hp : ∀ j s, ContinuousAt (fun x => p x j s) o)
    (hv : ∀ a s, ContinuousAt (fun x => v x a s) o)
    (hl : ∀ a, ContinuousAt (fun x => l x a) o)
    (hu : ∀ a, ContinuousAt (fun x => u x a) o)
    (he : ∀ a, 0 < value p (cell a) 1 o)
    (hw : ∀ a, given p (cell a) (fun x => v x a) o ∈ Ioo (l o a) (u o a)) :
    ∃ U : Set X, IsOpen U ∧ o ∈ U ∧ ∀ x ∈ U, ∀ a,
      0 < value p (cell a) 1 x ∧ given p (cell a) (fun y => v y a) x ∈ Ioo (l x a) (u x a) := by
  have hh : ∀ᶠ x in 𝓝 o, ∀ a,
      0 < value p (cell a) 1 x ∧ given p (cell a) (fun y => v y a) x ∈ Ioo (l x a) (u x a) := by
    refine eventually_all.mpr fun a => ?_
    have hf := conditional (pay:=fun x => v x a) hp (hv a) (he a)
    have hd := finite_value (pay:=1) (E:=cell a) hp (fun _ => continuousAt_const)
    exact (hd.eventually (lt_mem_nhds (he a))).and (((hl a).eventually_lt hf (hw a).1).and
      (hf.eventually_lt (hu a) (hw a).2))
  obtain ⟨U,hs,hU,ho⟩ := mem_nhds_iff.mp hh
  exact ⟨U,hU,ho,fun _ h => hs h⟩

end Region
end Tape
end RenewableSelfRevision.Recovery
