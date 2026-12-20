import RenewableSelfRevision.Kinetic.Arms
import RenewableSelfRevision.Predictor.Race

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor RenewableSelfRevision.Kinetic
open scoped Matrix Matrix.Norms.Operator NNReal

namespace Matched
variable {E S : Type*} [Fintype E] [Fintype S]

/-- At a fixed observed old orientation, the cell likelihood includes
the stage mark and all mode-dependent admission in the common prefix.
The hidden mode can be included in the prepared state. -/
structure Protocol (E S : Type*) [Fintype E] [Fintype S] where
  prior : E → ℝ
  law : Law prior
  cell : E → ℝ
  chance : ∀ i, cell i ∈ Set.Icc 0 1
  productive : 0 < ∑ i, prior i * cell i
  prepare : E → S → ℝ
  ready : ∀ i, Law (prepare i)

def condition (joint : E → S → ℝ) (x : S) :=
  (∑ i, joint i x) / (∑ i, ∑ y, joint i y)

def prepared (P : Protocol E S) (x : S) :=
  (∑ i, P.prior i * P.cell i * P.prepare i x) / (∑ i, P.prior i * P.cell i)

theorem is_law (P : Protocol E S) : Law (prepared P) := by
  refine ⟨fun x => div_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (P.law.nn _) (P.chance _).1) ((P.ready i).nn x))
      P.productive.le,?_⟩
  unfold prepared
  rw [←sum_div,sum_comm]
  simp only [←mul_sum,(P.ready _).sum,mul_one,div_self P.productive.ne']

/-- The factor may differ between runs, e.g. for different acquisition
histories. It cancels only because it is common across the hidden modes. -/
theorem posterior (P : Protocol E S) {joint : E → S → ℝ} {a : ℝ} (ha : 0 < a)
    (hj : ∀ i x, joint i x = a * (P.prior i * P.cell i * P.prepare i x)) :
    condition joint = prepared P := by
  ext x
  unfold condition prepared
  simp only [hj,←mul_sum,(P.ready _).sum,mul_one,mul_div_mul_left _ _ ha.ne']

theorem bias :
    let j : Bool → Bool → ℝ := fun e x =>
      if e = x then if e then 1/2 else 1/4 else 0
    (∑ e, j e true) / (∑ e, ∑ x, j e x) = 2/3 ∧ (2/3:ℝ) ≠ 1/2 := by norm_num

def synchronized : {a b : ℝ} → Jumps S a b → Prop
  | _,_, .empty _ => True
  | _,_, .add _ m l => m.kernel true = m.kernel false ∧ synchronized l

theorem jump_cost {a b : ℝ} {J : Jumps S a b} (h : synchronized J) : J.debt = 0 := by
  induction J with
  | empty => rfl
  | add _ _ _ ih => simp [Jumps.debt,h.1,ih h.2]

structure Aligned (P : Protocol E S) (A : Arm S) : Prop where
  stage : ∀ s, ∃ (joint : E → S → ℝ) (a : ℝ), 0 < a ∧
    (∀ i x, joint i x = a * (P.prior i * P.cell i * P.prepare i x)) ∧
    A.initial s = condition joint
  rate : A.rate true = A.rate false
  clocks : synchronized A.jumps

theorem aligned {P : Protocol E S} {A : Arm S} (h : Aligned P A) :
    A.initial true = A.initial false ∧ A.transition true = A.transition false ∧
    A.allowance = 0 ∧ ∀ v, A.signedMean v true = A.signedMean v false := by
  have hh (s) : A.initial s = prepared P := by
    obtain ⟨j,a,ha,hj,hs⟩ := h.stage s
    exact hs.trans (posterior P ha hj)
  have he := (hh true).trans (hh false).symm
  have hb := A.jumps.comparison (A.bound true) (A.bound false)
  change ‖A.transition true-A.transition false‖ ≤ _ at hb
  simp [h.rate,jump_cost h.clocks] at hb
  rw [sub_eq_zero] at hb
  refine ⟨he,hb,?_,?_⟩
  · simp [Arm.allowance,he,tv,h.rate,jump_cost h.clocks]
  intro v
  rw [Arm.signedMean,Arm.signedMean,he,hb]

theorem all_rows {D I : Type*} (P : D → Bool → Protocol E S)
    (A : D → Bool → Arm S) (v : I → S → ℝ)
    (h : ∀ d s, Aligned (P d s) (A d s)) (d : D) (i : I) :
    budget (A d) = 0 ∧ effect (A d) (v i) true = effect (A d) (v i) false ∧
    ∀ s, (A d s).signedMean (v i) true = (A d s).signedMean (v i) false := by
  have hh := fun s => aligned (h d s)
  refine ⟨by simp [budget,(hh _).2.2.1],?_,fun s => (hh s).2.2.2 _⟩
  simp only [effect,Arm.score,(hh _).2.2.2]


/-- Waiting all the way to the end of one slice after a designated
reaction only lowers the path mass by a positive factor. -/
structure Leg where
  rate : ℝ
  hazard : ℝ
  duration : ℝ
  after : ℝ
  gate : ℝ
  enabled : 0 < rate ∧ 0 ≤ hazard ∧ 0 < duration ∧ 0 ≤ after ∧ gate ∈ Set.Ioc 0 1

def Leg.chance (r : Leg) := Learning.repair r.rate r.hazard r.duration *
    exp (-(r.after*r.duration))*r.gate

theorem Leg.positive (r : Leg) : r.chance ∈ Set.Ioc 0 1 := by
  obtain ⟨hr,hh,ht,ha,hg⟩ := r.enabled
  have he := repair_range hr hh ht
  have hp := exp_pos (-(r.after*r.duration))
  exact ⟨mul_pos (mul_pos he.1 hp) hg.1,mul_le_one₀ (mul_le_one₀ he.2.le hp.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht.le)))) hg.1.le hg.2⟩

def readyMass (r : List Leg) := (r.map Leg.chance).prod

theorem path_mass (r : List Leg) : readyMass r ∈ Set.Ioc 0 1 := by
  induction r with
  | nil => exact ⟨zero_lt_one,le_rfl⟩
  | cons a r ih =>
    rw [readyMass,List.map_cons,List.prod_cons]
    exact ⟨mul_pos a.positive.1 ih.1,mul_le_one₀ a.positive.2 ih.1.le ih.2⟩

def cellMass (P : Protocol E S) (r : List Leg) (i : E) (x : S) :=
  readyMass r * (P.prior i * P.cell i * P.prepare i x)

theorem productive (P : Protocol E S) (r : List Leg) :
    0 < ∑ i, ∑ x, cellMass P r i x := by
  simp only [cellMass,←mul_sum,(P.ready _).sum,mul_one]
  exact mul_pos (path_mass r).1 P.productive

def law (P : Protocol E S) (r : List Leg) := condition (cellMass P r)

theorem common (P : Protocol E S) (r : List Leg) :
    law P r = prepared P := posterior P (path_mass r).1 (fun _ _ => rfl)

def twin (P : Protocol E S) (r : Bool → List Leg) {a b c : ℝ}
    (Q : ℝ → Mat S) (hQ : Bounded Q c) (J : Jumps S a b) : Arm S where
  start := a
  stop := b
  initial s := law P (r s)
  law s := by rw [common];exact is_law P
  rate _ := Q
  cap _ := c
  bound _ := hQ
  jumps := J

theorem twin_matched (P : Protocol E S) (r : Bool → List Leg) {a b c : ℝ}
    (Q : ℝ → Mat S) (hQ : Bounded Q c) {J : Jumps S a b} (hj : synchronized J) :
    Aligned P (twin P r Q hQ J) :=
  ⟨fun s => ⟨cellMass P (r s),readyMass (r s),(path_mass _).1,fun _ _ => rfl,rfl⟩,rfl,hj⟩

theorem matched_values (P : Protocol E S) (r : Bool → List Leg) {a b c : ℝ}
    (Q : ℝ → Mat S) (hQ : Bounded Q c) {J : Jumps S a b} (hj : synchronized J)
    (v : Fin 4 → S → ℝ) :
    let A := twin P r Q hQ J
    A.allowance = 0 ∧ ∀ i, A.signedMean (v i) true = A.signedMean (v i) false := by
  have hh := (aligned (twin_matched P r Q hQ hj)).2.2
  exact ⟨hh.1,fun _ => hh.2 _⟩


end Matched
end RenewableSelfRevision.Response
