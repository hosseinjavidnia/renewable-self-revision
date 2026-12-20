import RenewableSelfRevision.Founding.Opening
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open Guard Outcome RenewableSelfRevision.Predictor
variable {F γ b u q : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
variable (A : d.Ready F γ s l loss)
variable (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower)

theorem cascade {w : ℝ} (hw : w ∈ Ioc 0 F) (R : d.Cache → Bool → d.Ω → Path n)
    (D : ℝ) (Y : d.Screen) (j : ℕ) :
    let V := Y.rig A hb hu hq hc
    let V' := d.matchedAll.rig A hb hu hq hc
    let U := d.usable A R D hb hu hq hc
    let P := (d.matchedAll.latchAt R D).cohort b u q (d.start F γ s l loss)
    let pA := d.entrant s l loss
    let r := w*γ*pA*(u*q*i.lower/2)^j
    0 < r ∧ r ≤ V.repeated q j ∧
    V.repeated q j = F*γ*pA*(u*q*Y.signed true)^j ∧
    V.repeated q j ≤ V.returns j ∧ V.returns j ≤ U.returns j ∧
    V'.returns j ≤ U.returns j ∧ U.returns j ≤ P j ∧ P j ≤ i.upper^j ∧
    (∀ a : ℝ, (∀ m, a ≤ P m) → a ≤ 0) := by
  intro V V' U P pA r
  have ha : 0 < pA := lt_trans (by norm_num) (d.paid_row A).1.1
  have hg := A.prime.1
  have he := hu.1
  have hf := hq.1
  have hl := i.bounds.1
  have hh := hw.1
  refine ⟨by unfold r; positivity,?_,Y.all_reversed A hb hu hq hc j,
    reversed_subset V _,d.still_active R D A hb hu hq hc _ j,d.all_laws R D A hb hu hq hc j⟩
  apply le_trans _ (V.exercise hq.1.le j)
  have heq : ∑ x, V.ν x = F*γ*pA := (d.paid_row A).2.2.1
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw.2 hg.le) ha.le) (by positivity)

open RenewableSelfRevision.Perron RenewableSelfRevision.Sensitivity RenewableSelfRevision.Formation.Supply
/-- Each deposition parameter in the indicated range uses a common
apparatus, with one primer and the acquired records on its own row. -/
def Joined (a B t : ℝ) (g J D N : ℕ) (γ : ℝ) (s : Bool) (l : ℕ)
    (loss : d.Cache → ℝ) : Prop :=
  0.995 < d.entrant s l loss ∧
  ∀ x y, x ∈ Ioc (0:ℝ) 1 → y ∈ Ioc (0:ℝ) 1 →
  let F := fixture a B t D N x y g J
  let w := production (fixing g J) x y (seed a) g D
  ∃ A : d.Ready F γ s l loss,
    (∀ x, 0 < d.start F γ s l loss x →
      ∃ (z : d.Ω) (h : z ∈ d.steady true), x = d.login s (d.records h)) ∧
    ∀ (b u : ℝ) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower) (Y : d.Screen),
    (∀ (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (R : d.Cache → Bool → d.Ω → Path n)
      (D' : ℝ) (j : ℕ),
      let V := Y.rig A hb hu hq hc
      let V' := d.matchedAll.rig A hb hu hq hc
      let U := d.usable A R D' hb hu hq hc
      let P := (d.matchedAll.latchAt R D').cohort b u q (d.start F γ s l loss)
      let pA := d.entrant s l loss
      let r := w*γ*pA*(u*q*i.lower/2)^j
      0 < r ∧ r ≤ V.repeated q j ∧
      V.repeated q j = F*γ*pA*(u*q*Y.signed true)^j ∧
      V.repeated q j ≤ V.returns j ∧ V.returns j ≤ U.returns j ∧
      V'.returns j ≤ U.returns j ∧ U.returns j ≤ P j ∧ P j ≤ i.upper^j ∧
      (∀ a : ℝ, (∀ m, a ≤ P m) → a ≤ 0)) ∧
    (∀ reserve ∈ Icc (0:ℝ) 1, ∀ fresh free two : Bool,
      let L := Y.balancedLaw hb hu hc
      let φ := Screen.penalty L.d Y.frequency
      φ true < φ false ∧ Soft.costLimit
        (Y.measured b u hb hu hc (d.start F γ s l loss) reserve fresh free two)
        (log L.R) (φ fresh))

theorem joined {a B t : ℝ} {g J D N : ℕ}
    (h : ∀ x y, x ∈ Ioc (0:ℝ) 1 → y ∈ Ioc (0:ℝ) 1 →
      let f := fixture a B t D N x y g J
      f ∈ Ioc (0:ℝ) 1 ∧ production (fixing g J) x y (seed a) g D ∈ Ioc 0 f)
    (he : 0.995 < d.entrant s l loss) (hf : ∀ F ∈ Ioc (0:ℝ) 1, d.Ready F γ s l loss) :
    d.Joined a B t g J D N γ s l loss := by
  refine ⟨he,?_⟩
  intro x y hx hy F w
  obtain ⟨hF,hw⟩ := h x y hx hy
  let A := hf F hF
  refine ⟨A,fun _ => d.real_record A,?_⟩
  intro b u hb hu hc Y
  exact ⟨fun _ hq R D' j => d.cascade A hb hu hq hc hw R D' Y j,
    Y.planted hb hu hc A⟩

end RenewableSelfRevision.Recovery.Tape.Desk
