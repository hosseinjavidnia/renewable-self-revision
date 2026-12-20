import RenewableSelfRevision.Recovery.Commands
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
namespace Horizon
variable {S A : Type*} [Fintype S] (D B : Decision S A) (c : S → ℝ)


open Tape Outcome MeasureTheory
variable {n : ℕ} {α τ : ℝ} (d : Desk i n ε α τ)

/-- A decision may retain arbitrary paid history. The aperture for
feedback has only the displayed bit on both the altered and nominal
systems. The reserve margin of the nominal law is computed on paths
which actually get back to a covered state. -/
def recorded (x : S) (a : A) :=
  ∃ (s y turn pulse : Bool) (R : Bool → d.Ω → Path n) (U V : Bool → Set d.Ω),
    ¬ Desk.agrees i y turn pulse ∧ d.Allowed s R y turn pulse U ∧
    d.goal s R y ⊆ V y ∧
    D.leaf 1 x a ≤ d.score s R y U ∧ d.score s R y V ≤ D.truthful c x

def funded (x : S) :=
  ∃ (s : Bool) (R : Bool → d.Ω → Path n) (V : Bool → Set d.Ω),
    (∀ b, d.goal s R b ⊆ V b) ∧
    (d.μ.real (V true)+d.μ.real (V false))/2 ≤ close D B c x

/-- Either terminal race is still required. Removing every other
hazard can only increase service. -/
def demand (x : S) :=
  close D B 1 x ≤ 0.51 ∨ ∃ (E A Z : Set d.Ω), E ⊆ A ∪ Z ∧ close D B 1 x ≤ d.μ.real E ∧
    d.μ.real A ≤ rate i ∧ d.μ.real Z ≤ ε

theorem forcing (x : S) (b s : Bool) (R : Bool → d.Ω → Path n)
    (hu : d.top ≤ rate i) (h : close D B 1 x ≤ d.μ.real {w | point i (d.run s R b w)}) :
    demand D B d x := by
  right
  refine ⟨_,d.matchRace b,d.incident b,?_,h,(d.independent b).1.trans_le hu,d.margin b⟩
  intro w hw
  refine or_iff_not_imp_right.mpr fun hn => ?_
  have he := (wiring i (d.run s R b w)).mandatory hw
  rw [Desk.run,d.intact _ _ _ hn] at he
  change d.best b w ∨ false = true at he
  exact he.resolve_right Bool.false_ne_true

theorem fair (x : S) (s : Bool) (R : Bool → d.Ω → Path n)
    (hu : d.top ≤ rate i)
    (h : close D B 1 x ≤ (d.μ.real {w | point i (d.run s R false w)} +
       d.μ.real {w | point i (d.run s R true w)})/2) :
    demand D B d x := by
  rcases le_total (d.μ.real {w | point i (d.run s R false w)})
      (d.μ.real {w | point i (d.run s R true w)}) with hh|hh
  · exact forcing D B d x true s R hu (by linarith)
  exact forcing D B d x false s R hu (by linarith)

theorem prepared (hl : rate i-ε ≤ d.top)
    (hc : ∀ s, c s = 0 ∨ c s = 1)
    (h : ∀ s, c s = 1 → funded D B c d s)
    (ha : ∀ s, demand D B d s) :
    Bounds D B c i ε := by
  refine ⟨d.small,fun x => (hc x).elim (fun h => h.trans_le zero_le_one) Eq.le,?_,?_⟩
  · intro x
    rcases hc x with hx|hx
    · rw [hx,mul_zero]
      have hp : 0 ≤ c := fun x => (hc x).elim (fun e => e.ge) (fun e => zero_le_one.trans_eq e.symm)
      exact positive B x _ _ (fun y => positive D y _ _ hp : 0 ≤ D.truthful c)
    rw [hx,mul_one]
    obtain ⟨s,R,V,hm,hu⟩ := h x hx
    have hh (b : Bool) := (d.lower_rate b s R hl).trans (measureReal_mono (hm b))
    linarith [hh true,hh false]
  intro s
  rcases ha s with hw|⟨E,A,Z,hm,hu,h₁,h₂⟩
  · linarith [(target i).1,d.small.1]
  exact hu.trans ((measureReal_mono hm).trans ((measureReal_union_le ..).trans (add_le_add h₁ h₂)))

variable [Fintype A] (T : ∀ n, (cycle D B n).Alter)
theorem decisive {N : ℕ} (ht : small N ε) (hs : d.Socket) (hl : rate i-ε ≤ d.top)
    (hc : ∀ s, c s = 0 ∨ c s = 1)
    (h : ∀ s, c s = 1 → funded D B c d s)
    (ha : ∀ s, demand D B d s)
    (late : ∀ j < N, ∀ s a, 0 < (T (2*j)).K s a → a ≠ D.choice s →
      recorded D c d s a ∨ D.leaf 1 s a = 0 ∧ i.lower < D.truthful c s)
    (start : ∀ j < N, ∀ s a, 0 < (T (2*j+1)).K s a → a ≠ B.choice s →
      c s = 1 ∧ B.leaf (D.truthful 1) s a ≤ material i) :
    attacked (cycle D B) T 1 (2*N) ≤ run D B N ∧
    ∀ s, changed (cycle D B) T (2*N) s →
      attacked (cycle D B) T 1 (2*N) s < run D B N s := by
  refine compare D B c T (prepared D B c d hl hc h ha) ht ?_ start
  intro j hj x a hh he
  rcases late j hj x a hh he with ⟨s,y,w,p,R,U,V,hw,hu,hv,ht',hg⟩|⟨he,hg⟩
  · obtain ⟨h₁,h₂⟩ := d.command y s R hs U V hv hw hu
    exact ⟨ht'.trans h₁,((add_le_add_right ht' _).trans_lt h₂).trans_le hg⟩
  rw [he]
  exact ⟨zero_le_one,lt_trans (by cases i <;>norm_num [Plant.lower]) hg⟩

end Horizon
end RenewableSelfRevision.Recovery
