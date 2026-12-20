import RenewableSelfRevision.HistoricalTransitionAudit.Executed

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Cycles
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical ProbabilityTheory

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Process S Ω) (x : S) (E : Set Ω)
    {h c : ℝ}

def events (h : ℝ) (i : ℕ) := {w | P.next w (i*h) ∈ E}

theorem extend (n m : ℕ) :
    pending (events P E h) n (m+1) =
      (fun w => P.next w ((↑(n+m):ℝ)*h)) ⁻¹' Eᶜ ∩ pending (events P E h) n m := by
  ext w
  constructor
  · exact fun g => ⟨g m (by omega),fun k hk => g k (by omega)⟩
  · rintro ⟨a,b⟩ k hk
    rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl|hl
    · exact a
    exact b k hl

theorem observable (hh : 0<h)
    (hu : ∀ i, MeasurableSet[(P.view x).F (((i:ℕ)+1:ℝ)*h)] (events P E h i))
    (n m : ℕ) :
    (P.view x).Known (fun _ => ENNReal.ofReal ((↑(n+m):ℝ)*h))
      (pending (events P E h) n m) := by
  intro t ht
  have hi := (P.view x).inc
  let U := events P E h
  letI := (P.view x).F t
  by_cases hl : (↑(n+m):ℝ)*h ≤ t
  · simp only [ENNReal.ofReal_le_ofReal hl,true_and]
    have he : pending U n m = ⋂ k,⋂ _ : k<m,(U (n+k))ᶜ :=
      by ext w; simp [pending]
    rw [he]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro hk
    have hg : (↑(n+k):ℝ)+1≤(↑(n+m):ℝ) := by exact_mod_cast (show n+k+1≤n+m by omega)
    exact (hi ((mul_le_mul_of_nonneg_right hg hh.le).trans hl) _ (hu _)).compl
  have he : ¬ENNReal.ofReal ((↑(n+m):ℝ)*h) ≤ ENNReal.ofReal t :=
    fun h => hl ((ENNReal.ofReal_le_ofReal_iff ht).mp h)
  simp only [he,false_and,Set.setOf_false,MeasurableSet.empty]

theorem tested (hh : 0<h) (hc' : c≤1)
    (he : MeasurableSet E)
    (hu : ∀ i, MeasurableSet[(P.view x).F (((i:ℕ)+1:ℝ)*h)] (events P E h i))
    (hg : ∀ i : ℕ, ∀ᵐ w ∂P.law x,c ≤ (P.law (P.Z w (i*h))).real E) :
    Tested (events P E h) c (P.law x) := by
  intro n m
  let t : ℝ := (↑(n+m):ℝ)*h
  have ht : 0≤t := by unfold t;positivity
  have hτ : (P.view x).Down (fun _ => ENNReal.ofReal t) := by
    intro u _
    letI := (P.view x).F u
    by_cases h : ENNReal.ofReal t ≤ ENNReal.ofReal u <;> simp [h]
  let L := pending (events P E h) n m
  obtain ⟨hl,hm,hw⟩ := P.markov x _ L hτ (observable P x E hh hu n m)
    (fun _ _ => ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_ofReal ht] at hl hm hw
  have hw' := congrArg (fun M : Measure Ω => M Eᶜ) hw
  dsimp only at hw'
  rw [Measure.map_apply_of_aemeasurable hm he.compl,Measure.bind_apply he.compl hl,
    Measure.restrict_apply₀ (hm.nullMeasurable he.compl)] at hw'
  have h₁ : ∀ᵐ w ∂(P.law x).restrict L,
      P.law (P.Z w t) Eᶜ ≤ ENNReal.ofReal (1-c) := by
    filter_upwards [ae_restrict_of_ae (s:=L) (hg (n+m))] with w h
    rw [←ENNReal.ofReal_toReal (measure_ne_top (P.law _) _),←measureReal_def,
      measureReal_compl he,measureReal_univ_eq_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left h _)
  have h₂ := hw'.le.trans (lintegral_mono_ae h₁)
  rw [lintegral_const,Measure.restrict_apply_univ,mul_comm] at h₂
  have h₃ := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _)
    ENNReal.ofReal_ne_top) h₂
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hc')] at h₃
  rw [extend]
  exact h₃

end RenewableSelfRevision.HistoricalTransitionAudit.Cycles
