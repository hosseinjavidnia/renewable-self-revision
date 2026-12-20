import RenewableSelfRevision.Service.Bounds
import RenewableSelfRevision.Perron.Uniform
import RenewableSelfRevision.Order.Maximal

/-! A single probe consumes the ordered packets on its own stochastic
mode chain. A starting deficit fraction x means actual stock B−Bx. -/
noncomputable section
namespace RenewableSelfRevision.Duration
open Markov Markov.Law Reserve Filter Topology
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A) (L : S → A → List ℝ)
  {B x δ K U : ℝ} {w : List A} {i : S}

def fundedFrom (B x : ℝ) (i : S) (w : List A) :=
  funded B (B-B*x) (Q.book L i w)

def prob (B x : ℝ) (n : ℕ) (i : S) := Q.probability n i (fundedFrom Q L B x i)

/-- Uniform on every set with a given positive fraction of stock left. -/
def Reliable (h : ℝ → ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ θ : ℝ, θ < 1 → ∀ᶠ B in atTop,
    ∀ x ∈ Set.Icc (0:ℝ) (1-δ), ∀ i, θ < prob Q L B x (h B) i

/-- Uniform failure even from a full store. -/
def Unreliable (h : ℝ → ℕ) :=
  ∀ θ : ℝ, 0 < θ → ∀ᶠ B in atTop,
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ i, prob Q L B x (h B) i < θ

theorem limits_unique {h : ℝ → ℕ} (hr : Reliable Q L h) (o : S) :
    ¬Unreliable Q L h := by
  intro hu
  obtain ⟨B,hB,hB'⟩ := ((hr 1 one_pos (1/2) (by norm_num)).and
    (hu (1/2) (by norm_num))).exists
  exact (hB 0 (by simp) o).not_ge (hB' 0 (by simp) o).le

theorem complement (n : ℕ) (i : S) (P : List A → Prop) :
    Q.probability n i (fun v => ¬ P v) = 1 - Q.probability n i P := by
  rw [eq_sub_iff_add_eq,probability,probability,← expect_add,← Q.expect_const n i (1:ℝ)]
  apply Q.expect_congr
  intro v _ _
  by_cases h : P v <;> simp [h,expect_const]

theorem total_le (hB : 0 ≤ B) (hx : 0 ≤ x) (h : fundedFrom Q L B x i w) :
    Q.accumulated (net L) i w ≤ B := by
  have hn := mul_nonneg hB hx
  have he := ((funded_iff hn _).mp h) (Q.book L i w) [] (List.append_nil _).symm
  have hz := ((run_le hn _ _).mp he).1
  rw [book_sum] at hz
  linarith

theorem interval_funded (hB : 0 ≤ B) (hx : x ∈ Set.Icc (0:ℝ) (1-δ))
    (h : ∀ a b c, Q.book L i w = a ++ b ++ c → b.sum ≤ δ*B) :
    fundedFrom Q L B x i w := by
  have hn := mul_nonneg hB hx.1
  have hh := mul_le_mul_of_nonneg_left hx.2 hB
  apply (funded_iff hn _).mpr
  intro u v e
  rw [run_le hn]
  constructor
  · have hu := h [] u v e
    linarith
  · intro a b hab
    rw [hab] at e
    linarith [h a b v e]

theorem good_funded (hB : 0 ≤ B) (hx : x ∈ Set.Icc (0:ℝ) (1-δ))
    (hk : 0 ≤ K) (hL : boundedLists L K) (hu : U+2*K ≤ δ*B)
    (h : Q.good (net L) i U w) : fundedFrom Q L B x i w :=
  interval_funded Q L hB hx fun a b c e => (Q.any_interval L hk hL h a b c e).trans hu

variable [Fintype S] (o : S)

def mean (L : S → A → List ℝ) := Q.center o (Q.row (net L))

def variance (L : S → A → List ℝ) :=
  (Wiener.energy (Lower.lawMap Q o (net L)) (ContinuousLinearMap.id ℝ ℝ) : ℝ)

theorem variance_nn : 0 ≤ variance Q o L := NNReal.coe_nonneg _

end RenewableSelfRevision.Duration
