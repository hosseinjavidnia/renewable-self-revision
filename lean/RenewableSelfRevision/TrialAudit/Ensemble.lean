import RenewableSelfRevision.TrialAudit.Lottery
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical
open WitnessAudit.Graph
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Type} [Fintype S] {d : Ω → Net S} {seed : S}
    {s η f p r t h q : ℝ}

variable {A : Set Ω}
theorem mask_prob (L : Law d seed A μ s η p r t h q f) :
    μ.real (⋂ i, pattern d i) = f^2 * (1-f)^2 := by
  haveI := L.mask.isProbabilityMeasure
  rw [intersection L.mask]
  simp [Fin.prod_univ_succ,pattern,measureReal_compl (L.enable _ _).1,
    (L.enable _ _).2,measureReal_univ_eq_one]
  ring

def other (n : ℕ) (s η r t h q f : ℝ) :=
  s*η*f^2*(1-f)^2*r*offered (n-1) r*(offered n t)^2*offered n h*(offered n q)^2
def lowerRate (n : ℕ) (s η r t h q f : ℝ) :=
  (1-2/((n:ℝ)-1))*other n s η r t h q f

theorem product (L : Law d seed A μ s η p r t h q f) :
    μ.real (⋂ i, qualify d seed A i) =
    μ.real (bad (fun w => (d w).arcs))ᶜ * other (Fintype.card S) s η r t h q f := by
  have hc : Fintype.card {i // i ≠ seed} = Fintype.card S - 1 := by
    simp [Fintype.card_subtype_compl]
  have he : μ.real {w | door d seed w} = offered (Fintype.card S - 1) r := by
    rw [←hc]
    exact L.extra.chance
  rw [intersection L.independent]
  simp only [qualify,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.prod_univ_zero,mul_one,L.activated,L.shell,he,mask_prob L,other]
  have hi (z) : μ.real {w | ∃ i, (d w).mount i z} = offered (Fintype.card S) t :=
    (L.mount z).chance
  have hj (z) : μ.real {w | ∃ i, (d w).switch i z} = offered (Fintype.card S) q :=
    (L.change z).chance
  have hk : μ.real {w | ∃ i, (d w).intake i} = offered (Fintype.card S) h := L.intake.chance
  rw [hi,hi,hj,hj,hk]
  ring

theorem bound (L : Law d seed A μ s η p r t h q f)
    (hm : 1 < Fintype.card S) (hu : p ≤ 1) (hl : 4*log (Fintype.card S)/Fintype.card S ≤ p) :
    lowerRate (Fintype.card S) s η r t h q f ≤
      μ.real {w | w ∈ A ∧ (d w).renewable} := by
  haveI := L.mask.isProbabilityMeasure
  have hn : 0 ≤ other (Fintype.card S) s η r t h q f := by
    have hc : Fintype.card {i // i ≠ seed} = Fintype.card S - 1 := by
      simp [Fintype.card_subtype_compl]
    have h1 := (show 0 ≤ μ.real _ from measureReal_nonneg).trans_eq L.extra.chance
    rw [hc] at h1
    have h2 := (show 0 ≤ μ.real _ from measureReal_nonneg).trans_eq L.intake.chance
    have h3 := (show 0 ≤ μ.real _ from measureReal_nonneg).trans_eq L.shell
    have h4 := (show 0 ≤ μ.real _ from measureReal_nonneg).trans_eq L.activated
    unfold other
    positivity
  refine le_trans (mul_le_mul_of_nonneg_right (L.graph.high hm hu hl) hn) ?_
  rw [← product L]
  refine measureReal_mono ?_
  intro w hw
  exact ⟨Set.mem_iInter.mp hw 0,Net.renewable_of
    (drawn (L.start w) (L.gate w) (L.damaged w) (L.need w) (L.fits w) hw)⟩

end RenewableSelfRevision.TrialAudit
