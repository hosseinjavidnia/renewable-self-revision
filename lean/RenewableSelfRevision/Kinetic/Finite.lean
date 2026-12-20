import RenewableSelfRevision.Kinetic.Cylinder
import RenewableSelfRevision.Renewal.Series

/-! The ready label in a finite copy list includes the position.
At a given position the two local slots store the resident and the
unique copy. Only a tagged renewal advances to the next position. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Relight
open Chamber Chamber.TestRun Renewal
open scoped Classical ENNReal NNReal

def face (i : Fin 4) : Bool := i.val % 2 == 1
def name (i : Fin 4) (c : Bool) : Fin 5 :=
  if c = face i then i.castSucc else i.succ

def chemistry (i : Fin 4) (e : Bool) : Rates Bool Unit :=
  {driver e with promote := fun _ => if i = 3 then 0 else 1}

theorem successive (i : Fin 4) :
    name i (face i) = i.castSucc ∧ name i (!face i) = i.succ ∧
    ∀ c, 0 < mix (face i) c ↔ name i c = i.succ := by
  refine ⟨by simp [name],by simp [name],?_⟩
  intro c
  have hn : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  cases c <;> cases he : face i <;> simp [name,mix,he,hn]

theorem locked (e : Bool) (x : Z) (u : Command) (c : Bool) :
    hazard cap price mix (chemistry 3 e) u x (.promote c) = 0 := by
  simp [hazard,rate,chemistry]
  split <;> rfl

theorem unlocked (i : Fin 4) (hi : i ≠ 3) (e : Bool) : chemistry i e = driver e := by
  simp [chemistry,hi,driver,clocks]

theorem same_ready (i j : Fin 4) (h : i.val+1 = j.val) :
    name i (!face i) = name j (face j) ∧ source (!face i) = source (face j) := by
  rw [(successive i).2.1,(successive j).1]
  refine ⟨Fin.ext h,?_⟩
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h

def segment (p : Fin 4 → ℝ) (i j : Fin 4) := if i.val+1 = j.val then p i else 0
def resident (i : Fin 4) : ℝ := if i = 0 then 1 else 0

theorem ends (p : Fin 4 → ℝ) :
    mass resident (segment p) 3 = p 0 * p 1 * p 2 ∧
    mass resident (segment p) 4 = 0 := by
  norm_num [Renewal.mass,resident,segment,tailWeight,Fin.sum_univ_succ]
  ring

def selectedMass (R : Intensity) (t : ℝ≥0) (i : Fin 4) :=
  (series R t (face i) 1 (chosen (face i) 1)).toReal

theorem strictly (R : Intensity) {t : ℝ≥0} (ht : 0 < t) (i : Fin 4) :
    0 < selectedMass R t i ∧ selectedMass R t i ≤ 1 := by
  refine ⟨ENNReal.toReal_pos (selected R t ht _ _).ne' (PMF.apply_ne_top _ _),?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [PMF.coe_le_one])

theorem terminal (R : Intensity) {t : ℝ≥0} (ht : 0 < t) (p : Fin 4 → ℝ)
    (h : ∀ i, i ≠ 3 → selectedMass R t i ≤ p i) :
    0 < mass resident (segment p) 3 ∧ mass resident (segment p) 4 = 0 := by
  rw [(ends p).1,(ends p).2]
  have hp (i : Fin 4) (hi : i ≠ 3) := (strictly R ht i).1.trans_le (h i hi)
  exact ⟨mul_pos (mul_pos (hp 0 (by decide)) (hp 1 (by decide))) (hp 2 (by decide)),rfl⟩

end RenewableSelfRevision.Kinetic.Relight
