import RenewableSelfRevision.Entry.Clock

/-! Allow separate events controlling each side. The terminal test may
vanish on a large part of the upper event. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Upper
open scoped Topology Classical
variable {S A : Type*} [Fintype A]
  (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop) (Z : Experiment)

def UpperTest :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∃ (m : ℕ → ℕ) (a : ℕ → ℝ), Clock m ∧ Cost a ∧
      ∀ᶠ n in atTop, ∃ i, Z B ε n ≤ a n * mass p i (F B (2*ε) i) (m n)

def LowerTest :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∃ (m : ℕ → ℕ) (a : ℕ → ℝ), Clock m ∧ Cost a ∧
      ∀ᶠ n in atTop, ∃ i, a n * mass p i (F B (ε/2) i) (m n) ≤ Z B ε n

variable {p F Z} {b c r d : ℝ}

theorem UpperTest.below (h : UpperTest p F Z) (hu : Ordered p F b r) (hd : r < d) :
    EventuallyBelow Z b d := by
  filter_upwards [h,hu,eventually_gt_atTop (0:ℝ)] with B hb hr hp
  filter_upwards [hb,widen.eventually hr] with ε he hh
  obtain ⟨m,a,hm,ha,hn⟩ := he
  have he' : b+r/B^2 < b+d/B^2 :=
    add_lt_add_left (div_lt_div_of_pos_right hd (sq_pos_of_pos hp)) _
  filter_upwards [hn,hm.cofinal.eventually hh,upper_price hm ha he',ha.positive]
    with n hi hl hc ha'
  obtain ⟨i,hi⟩ := hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (hl i) ha'.le).trans hc)

theorem LowerTest.above (h : LowerTest p F Z) (hl : OrderedLower p F b r) (hd : d < r) :
    EventuallyAbove Z b d := by
  filter_upwards [h,hl,eventually_gt_atTop (0:ℝ)] with B hb hr hp
  filter_upwards [hb,narrow.eventually hr] with ε he hh
  obtain ⟨m,a,hm,ha,hn⟩ := he
  have he' : b+d/B^2 < b+r/B^2 :=
    add_lt_add_left (div_lt_div_of_pos_right hd (sq_pos_of_pos hp)) _
  filter_upwards [hn,hm.cofinal.eventually hh,lower_price hm ha he',ha.positive]
    with n hi hu hc ha'
  obtain ⟨i,hi⟩ := hi
  exact hc.trans ((mul_le_mul_of_nonneg_left (hu i) ha'.le).trans hi)

theorem transfer {T C : Type*} [Fintype C]
    {q : T → List C → ℝ} {G : ℝ → ℝ → T → List C → Prop}
    (hu : ∀ r, c < r → Ordered p F b r) (hl : ∀ r, r < c → OrderedLower q G b r)
    (hz : Growing Z) (h1 : UpperTest p F Z) (h2 : LowerTest q G Z) :
    Estimates Z b c := by
  refine ⟨hz,?_,?_⟩
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := exists_between ha
    exact h1.below (hu r hr) hr'
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := exists_between ha
    exact h2.above (hl r hr') hr

theorem transfer_bounds (h : Bounds p F b c) (hz : Growing Z)
    (h1 : UpperTest p F Z) (h2 : LowerTest p F Z) :
    Estimates Z b c := transfer h.upper h.lower hz h1 h2

end RenewableSelfRevision.Entry
