import RenewableSelfRevision.Order.Upper

/-!
# Inverse-square order on the finite history tree

All constants are independent of time, starting mode, tolerance and capacity.
For arbitrary admissible tests the inner and outer conditions are separate.
For plain solvency the final theorem supplies both conditions from definitions.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law MeasureTheory Filter Set Topology Reserve Real
open scoped Classical

variable {S A E κ ι V : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : Law S A) (o : S) (Y : S → A → E)
    (L : κ → S → A → List ℝ) (P : E →L[ℝ] V)
    (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
    {γ : ℝ} {F : ℝ → ℝ → S → List A → Prop} {F₀ : ℝ → S → List A → Prop}

def TwoSided (F : ℝ → ℝ → S → List A → Prop) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
    exp (n * (-b / B^2)) ≤ Q.probability n i (F B ε i) ∧
    Q.probability n i (F B ε i) ≤ exp (n * (-a / B^2))

def PositiveCycle : Prop :=
  ∃ j i w, Q.admissible i w ∧ Q.last i w = i ∧ 0 < Q.accumulated (net (R j)) i w

theorem inverse_square
    (hy : Q.center o (Q.row Y) = 0)
    (hl : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hγ : 0 < γ) (hg : γ ≤ 1) (hv : PositiveCycle Q R)
    (hf : ∀ᶠ B in atTop, Lower.sufficient Q Y L P R (box ι γ) F B B)
    (hu : ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w → F B ε i w →
      Q.endpoints R (inRegion (box ι 1) B) 0 i w) :
    TwoSided Q F := by
  obtain ⟨j,i,w,ha,hc,hp⟩ := hv
  obtain ⟨a,ha',h₁⟩ := inverse_upper Q o Y R ℓ (F := F) hy (he j)
    (cycle_direction Q o Y R ℓ (he j) ha hc hp) (by
      filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with B hb hB
      exact fun ε hε i w hw hf' => endpoints_segments Q R j hB (hb ε hε i w hw hf'))
  obtain ⟨b,_,h₂⟩ := inverse_lower Q o Y L P R ℓ hy hl he hγ hg hf
  refine ⟨a,max a b,ha',le_max_left _ _,?_⟩
  filter_upwards [h₁,h₂] with B h₁' h₂'
  intro ε hε
  filter_upwards [h₁' ε hε,h₂' ε hε] with n hn hm
  intro i
  exact ⟨le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (neg_le_neg (le_max_right _ _)) (sq_nonneg _))
    (Nat.cast_nonneg _))) (hm i),hn i⟩

theorem inverse_square_no_mark
    (hy : Q.center o (Q.row Y) = 0)
    (hl : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hγ : 0 < γ) (hg : γ ≤ 1) (hv : PositiveCycle Q R)
    (hf : ∀ᶠ B in atTop, Lower.sufficient Q Y L (0 : E →L[ℝ] ℝ) R (box ι γ)
      (fun B _ => F₀ B) B B)
    (hu : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → F₀ B i w →
      Q.endpoints R (inRegion (box ι 1) B) 0 i w) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i,
      exp (n * (-b / B^2)) ≤ Q.probability n i (F₀ B i) ∧
      Q.probability n i (F₀ B i) ≤ exp (n * (-a / B^2)) := by
  obtain ⟨a,b,ha,hb,h⟩ := inverse_square Q o Y L (0 : E →L[ℝ] ℝ) R ℓ hy hl he hγ hg hv hf
    (hu.mono fun _ h _ _ => h)
  exact ⟨a,b,ha,hb,h.mono (fun _ hh => hh 1 one_pos)⟩

def solvent (B : ℝ) (i : S) (w : List A) :=
  (∀ j, funded B B (Q.book (L j) i w)) ∧ (∀ j, funded B B (Q.book (R j) i w))

omit [Fintype S] [Fintype ι] [Fintype κ] in
theorem solvent_endpoints {B : ℝ} (hB : 0 < B) (i : S) (w : List A)
    (h : solvent Q L R B i w) :
    Q.endpoints R (inRegion (box ι 1) B) 0 i w := by
  refine (inner_everyStep Q R hB (show B ≤ B*1 by simp) ?_).1
  intro j
  apply (funded_iff (x := 0) le_rfl _).mp
  simpa using h.2 j

theorem solvent_inverse_square
    (hy : Q.center o (Q.row Y) = 0)
    (hl : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hv : PositiveCycle Q R) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i,
      exp (n * (-b / B^2)) ≤ Q.probability n i (solvent Q L R B i) ∧
      Q.probability n i (solvent Q L R B i) ≤ exp (n * (-a / B^2)) := by
  apply inverse_square_no_mark Q o Y L R ℓ hy hl he one_pos le_rfl hv
  · exact .of_forall fun _ _ _ _ _ _ _ hl hr _ => ⟨hl,hr⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    exact fun i w _ => solvent_endpoints Q L R hB i w

end RenewableSelfRevision.Order
