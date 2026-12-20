import RenewableSelfRevision.Entry.Prefix

/-! A fixed paid prefix at each capacity. The zero before the prefix has
finished keeps the finite-time experiment unconditional. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Upper Markov Markov.Law
open scoped Topology Classical
variable {S A : Type*}

structure Installation (S A : Type*) where
  length : ℝ → ℕ
  mass : ℝ → ℝ
  start : ℝ → S
  terminal : ℝ → List A → ℝ
  entry : ∀ B, 0 < mass B ∧ mass B ≤ 1
  prob : ∀ B w, 0 ≤ terminal B w ∧ terminal B w ≤ 1

namespace Installation
variable (I : Installation S A)
    (service : ℝ → S → List A → Prop)
    (score : S → List A → ℝ) (withEntry : ℝ → List A → ℝ)

def trial : Trial S A where
  steps := fun B n => n - I.length B
  price := fun B n => if I.length B ≤ n then I.mass B else 0
  start := fun B _ => I.start B
  terminal := fun B _ => I.terminal B
  admissible := fun B _ => service B (I.start B)
  discrepancy := fun B _ => withEntry B
  clock := Eventually.of_forall fun B => Clock.delay (I.length B)
  paid := by
    refine Eventually.of_forall (fun B => ⟨?_,?_⟩)
    · filter_upwards [eventually_ge_atTop (I.length B)] with n hn
      simpa only [if_pos hn] using (I.entry B).1
    · refine (Cost.constant (I.entry B).1).negligible.congr' ?_
      filter_upwards [eventually_ge_atTop (I.length B)] with n hn
      rw [if_pos hn]
  nonneg := fun B _ => by split <;> simp [(I.entry B).1.le]
  prob := fun B _ => I.prob B

variable [Fintype A] (p : S → List A → ℝ)

theorem early {B : ℝ} (ε : ℝ) {n : ℕ} (h : n < I.length B) :
    (I.trial service withEntry).result p B ε n = 0 := by
  simp [Trial.result,trial,not_le.mpr h]

variable (lowerService : ℝ → S → List A → Prop)

def success :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ δ : ℝ, 0 < δ ∧
    ∀ w, 0 < p (I.start B) w → filtered lowerService score B ε (I.start B) w →
      service B (I.start B) w ∧ δ ≤ I.terminal B w

theorem fixed_estimates {b c : ℝ} (hp : ∀ i w, 0 ≤ p i w)
    (hu : ∀ r, c < r → Ordered p (filtered service score) b r)
    (hl : ∀ r, r < c → OrderedLower p (filtered lowerService score) b r)
    (hmark : ∀ᶠ B in atTop, ∃ d : ℝ, ∀ w,
      |withEntry B w - score (I.start B) w| ≤ d)
    (ht : I.success service score p lowerService) :
    Estimates ((I.trial service withEntry).result p) b c := by
  let T := I.trial service withEntry
  have hm : T.EntryMark p score := by
    apply T.bounded_bill
    filter_upwards [hmark] with B hb
    obtain ⟨d,hd⟩ := hb
    exact ⟨d,Eventually.of_forall fun _ w _ _ => hd w⟩
  apply T.terminal_estimates p hp hu hl
  · exact T.prefix_upper p score service hm (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ _ _ _ h => h)
  · apply T.prefix_lower p score lowerService hm
    filter_upwards [ht] with B hb
    filter_upwards [hb] with ε he
    obtain ⟨δ,hd,hg⟩ := he
    exact ⟨δ,hd,Eventually.of_forall fun _ w _ => hg w⟩

theorem preserved {b c : ℝ} (h : Bounds p (filtered service score) b c)
    (hmark : ∀ᶠ B in atTop, ∃ d : ℝ, ∀ w,
      |withEntry B w - score (I.start B) w| ≤ d)
    (ht : I.success service score p service) :
    let Z := (I.trial service withEntry).result p
    (∀ᶠ B in atTop, finiteRate (gammaHi Z B) ∧ finiteRate (gammaLo Z B)) ∧
    Tendsto (fun B => B^2 * (b - (gammaHi Z B).toReal)) atTop (𝓝 (-c)) ∧
    Tendsto (fun B => B^2 * (b - (gammaLo Z B).toReal)) atTop (𝓝 (-c)) :=
  (I.fixed_estimates service score withEntry p service h.nn h.upper h.lower hmark ht).capacity

end Installation

theorem norm_correction {X : Type*} [NormedAddCommGroup X] (x y : X) :
    |‖x+y‖ - ‖x‖| ≤ ‖y‖ := by
  simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x+y) x

theorem deficit_correction (x y : ℝ) : |-(x+y) - (-x)| ≤ |y| := by
  rw [show -(x+y)-(-x) = -y by ring,abs_neg]

end RenewableSelfRevision.Entry
