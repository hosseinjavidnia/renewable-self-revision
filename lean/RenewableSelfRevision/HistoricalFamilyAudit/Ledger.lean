import RenewableSelfRevision.HistoricalFamilyAudit.Saturation
import RenewableSelfRevision.HistoricalFamilyAudit.Attendance

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Balance
open HistoricalDynamics Finset
variable {I J Z : Type*} [Fintype I] [Fintype J] [DecidableEq Z]
    (p : Balance I J) (s : Supply I J) (z : ℕ → Z)

def work (n k : ℕ) := during p.E (s.g-p.μ) p.H (gate z p.ρ) n k
def maintenance (n k : ℕ) (i : I) := during (p.Q i) (s.a i) p.H (fun _ => p.d i) n k
def revision (n k : ℕ) (j : J) := during (p.U j) (s.b j) p.H (gate z (p.r j)) n k

def energy (n k : ℕ) := total (p.work s z n k) (p.maintenance s n k) (p.revision s z n k)
def fee (n : ℕ) := gate z p.ρ n + (∑ i,p.d i) + ∑ j,gate z (p.r j) n

def exportAt (F : ℝ) (n k : ℕ) :=
  p.μ + (F-p.purchased s (p.work s z n k) (p.maintenance s n k) (p.revision s z n k))

omit [Fintype I] [Fintype J] in
theorem caps (hs : p.renewable s) (n k : ℕ) : p.work s z n k ≤ p.E ∧
    (∀ i,p.maintenance s n k i ≤ p.Q i) ∧ (∀ j,p.revision s z n k j ≤ p.U j) := by
  obtain ⟨hw,hq,hu⟩ := p.simultaneous s hs z n
  cases k with
  | zero =>
    simp only [work,maintenance,revision,during,fill,hw,hq,hu]
    exact ⟨sub_le_self _ (feeBounds z p.toll.le n).1,fun i => sub_le_self _ (p.insult i),
      fun j => sub_le_self _ (feeBounds z (p.cost j) n).1⟩
  | succ k =>
    exact ⟨min_le_left _ _,fun _ => min_le_left _ _,fun _ => min_le_left _ _⟩

theorem end_epoch (hs : p.renewable s) (n : ℕ) :
    p.energy s z n p.H = total p.E p.Q p.U := by
  have he := p.simultaneous s hs z (n+1)
  have hw : p.work s z n p.H = p.E := he.1
  have hq : p.maintenance s n p.H = p.Q := funext he.2.1
  have hu : p.revision s z n p.H = p.U := funext he.2.2
  rw [energy,hw,hq,hu]

theorem start_epoch (hs : p.renewable s) (n : ℕ) :
    p.energy s z n 0 + p.fee z n = total p.E p.Q p.U := by
  obtain ⟨hw,hq,hu⟩ := p.simultaneous s hs z n
  unfold energy maintenance revision
  simp only [work,during,fill,hw,hq,hu]
  exact p.boundary z p.E p.Q p.U n

theorem operation (hs : p.renewable s) {F : ℝ}
    (hf : s.g + (∑ i,s.a i) + (∑ j,s.b j) + 1 ≤ F) (n k : ℕ) :
    1+p.μ ≤ p.exportAt s z F n k ∧
      p.energy s z n (k+1) + p.exportAt s z F n k = p.energy s z n k + F := by
  obtain ⟨hw,hq,hu⟩ := p.caps s z hs n k
  obtain ⟨ha,hb⟩ := p.one_packet s hw hq hu hs hf
  exact ⟨by unfold exportAt; linarith,hb⟩

theorem inside (hs : p.renewable s) {F : ℝ}
    (hf : s.g + (∑ i,s.a i) + (∑ j,s.b j) + 1 ≤ F) (n k : ℕ) :
    p.energy s z n k + p.fee z n + ∑ i ∈ range k,p.exportAt s z F n i =
      total p.E p.Q p.U + k*F := by
  induction k with
  | zero => simpa using p.start_epoch s z hs n
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith [(p.operation s z hs hf n k).2]

theorem accumulated (hs : p.renewable s) {F : ℝ}
    (hf : s.g + (∑ i,s.a i) + (∑ j,s.b j) + 1 ≤ F) (n k : ℕ) :
    let prior := ∑ j ∈ range n, (p.fee z j+∑ i ∈ range p.H,p.exportAt s z F j i)
    p.energy s z n k + prior + p.fee z n + (∑ i ∈ range k,p.exportAt s z F n i) -
      (n*p.H+k:ℕ)*F = total p.E p.Q p.U := by
  intro prior
  have hp : prior = n*((p.H:ℝ)*F) := by
    have hu (j : ℕ) : p.fee z j+∑ i ∈ range p.H,p.exportAt s z F j i = p.H*F := by
      have hh := p.inside s z hs hf j p.H
      rw [p.end_epoch s z hs j] at hh
      linarith
    simp [prior,hu]
  rw [hp,Nat.cast_add,Nat.cast_mul]
  linarith [p.inside s z hs hf n k]

end RenewableSelfRevision.HistoricalFamilyAudit.Balance
