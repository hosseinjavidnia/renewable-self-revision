import RenewableSelfRevision.HistoricalTransitionAudit.Executed

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Contacts
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {s d : ℝ}

def loss (s d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s,-s,0,0;-d,s+d,-s,0;-d,0,s+d,-s;-d,0,0,s+d]

def answer (s d : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  let a := s/(s+d)
  (v 0/s + (v 1 + a*v 2 + a^2*v 3)/(s+d))/a^3

def solve (s d : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let x := answer s d v
  let z := (v 3+d*x)/(s+d)
  let y := (v 2+d*x+s*z)/(s+d)
  let w := (v 1+d*x+s*y)/(s+d)
  ![x,w,y,z]

theorem check (hs : 0 < s) (hd : 0 < d) (v : Fin 4 → ℝ) :
    loss s d *ᵥ solve s d v = v := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,loss,solve]
  · unfold answer;dsimp;field_simp;ring
  all_goals field_simp
  all_goals ring

theorem unit (hs : 0 < s) (hd : 0 < d) : IsUnit (loss s d).det := by
  rw [←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_surjective_iff_isUnit]
  exact fun v => ⟨_,check hs hd v⟩

theorem inverse (hs : 0 < s) (hd : 0 < d) (v : Fin 4 → ℝ) :
    ((loss s d)⁻¹ *ᵥ v) 0 = answer s d v := by
  have he := congrArg (fun u => (loss s d)⁻¹ *ᵥ u) (check hs hd v)
  dsimp only at he
  rw [mulVec_mulVec,nonsing_inv_mul _ (unit hs hd),one_mulVec] at he
  rw [←he]
  rfl

theorem mean (hs : 0 < s) (hd : 0 < d) :
    let a := s/(s+d)
    ((loss s d)⁻¹ *ᵥ (fun _ => 1)) 0 = (1/s+(1+a+a^2)/(s+d))/a^3 := by
  simp [inverse hs hd,answer]

theorem success (hs : 0 < s) (hd : 0 < d) :
    ((loss s d)⁻¹ *ᵥ ![0,0,0,s]) 0 = 1 := by
  simp [inverse hs hd,answer]
  field_simp

theorem killed (hs : 0 < s) (hd : 0 < d) : Killed (-loss s d) := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [loss,hs.le,hd.le]
  intro i
  fin_cases i <;> simp [loss,Fin.sum_univ_succ]
  linarith

end RenewableSelfRevision.HistoricalTransitionAudit.Contacts
