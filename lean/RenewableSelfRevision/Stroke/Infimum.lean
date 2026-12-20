import RenewableSelfRevision.Stroke.Range

/-! Identification at a finite minimiser, and separately at perfect correlation. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)

def rate (ρ : Coupling) (B : ℕ) := sInf (Set.range ((device ρ B).pressure mark))

theorem terminal (hr : ρ.val = 1) (hB : 0 < B) :
    IsGLB (Set.range ((device ρ B).pressure mark)) (log (cos (high B))) := by
  have hh (t : ℝ) : cos (high B) ≤ root ρ B t ∧
      root ρ B t ≤ cos (high B) + exp (-t)/2 := by
    have hu := product ρ t
    rw [hr] at hu
    have he : 2*scale ρ t = 1 := by nlinarith [scale_pos ρ t]
    simpa only [he,one_mul,left,hr,cosh_sub_sinh] using high_bounds ρ t B
  constructor
  · rintro _ ⟨t,rfl⟩
    exact log_le_log (cos_high_pos hB) (hh t).1
  · intro x hx
    have ht := (tendsto_exp_neg_atTop_nhds_zero.div_const 2).const_add (cos (high B))
    rw [zero_div,add_zero] at ht
    apply ge_of_tendsto (ht.log (cos_high_pos hB).ne')
    exact .of_forall fun t => le_trans
      (show x ≤ log (root ρ B t) from hx ⟨t,rfl⟩)
        (log_le_log (root_pos ρ t B) (hh t).2)

def pick (ρ : Coupling) (B : ℕ) :=
  if h : 0 < B ∧ ρ.val < 1 then (minimum_ex ρ h.1 h.2).choose else 0

theorem attained (hr : ρ.val < 1) (hB : 0 < B) :
    0 ≤ pick ρ B ∧ B * pick ρ B ≤ bound ρ ∧
    IsLeast (Set.range ((device ρ B).pressure mark)) (log (root ρ B (pick ρ B))) := by
  rw [pick,dif_pos (show 0 < B ∧ ρ.val < 1 from ⟨hB,hr⟩)]
  obtain ⟨h,h',hm⟩ := (minimum_ex ρ hB hr).choose_spec
  refine ⟨h,h',⟨_,rfl⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  exact log_le_log (root_pos ρ _ B) (hm t)

theorem pressure_inf (hB : 0 < B) :
    IsGLB (Set.range ((device ρ B).pressure mark)) (rate ρ B) := by
  have he : ∃ t, IsGLB (Set.range ((device ρ B).pressure mark)) t := by
    rcases ρ.property.2.eq_or_lt with h|h
    · exact ⟨_,terminal ρ h hB⟩
    · exact ⟨_,(attained ρ h hB).2.2.isGLB⟩
  obtain ⟨t,ht⟩ := he
  exact isGLB_csInf (Set.range_nonempty _) ⟨t,ht.1⟩

theorem interior_value (hr : ρ.val < 1) (hB : 0 < B) :
    rate ρ B = log (root ρ B (pick ρ B)) :=
  (pressure_inf ρ hB).unique (attained ρ hr hB).2.2.isGLB

theorem centered (hr : ρ.val < 1) (hB : 0 < B) :
    ((device ρ B).tilt mark (pick ρ B)).localMean mark i = 0 := by
  have hm : IsMinOn ((device ρ B).pressure mark) Set.univ (pick ρ B) :=
    fun t _ => (attained ρ hr hB).2.2.2 ⟨t,rfl⟩
  exact (hm.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero
    ((device ρ B).pressure_regular mark i (pick ρ B)).2

theorem physical_rate (hB : 0 < B) :
    Upper.gammaSup (device ρ B).weight (band (device ρ B) mark) i 0 = rate ρ B ∧
    Upper.gammaInf (device ρ B).weight (band (device ρ B) mark) i 0 = rate ρ B :=
  current_rate (device ρ B) mark i (pressure_inf ρ hB)

end RenewableSelfRevision.Stroke
