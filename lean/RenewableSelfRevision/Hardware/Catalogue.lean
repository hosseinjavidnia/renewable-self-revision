import RenewableSelfRevision.Hardware.Matching

open Real Set MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware.Compatibility

abbrev Reaction (V E : Type*) := (V × Bool) ⊕ (E × Bool × Bool)
abbrev Key (V E : Type*) := Reaction V E ⊕ V

variable {V E Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : Compatibility V E) (M : Marks (Key V E) μ)

def vertex (i : V) (b : Bool) : Key V E := .inl (.inl (i,b))
def edge (i : E) (b d : Bool) : Key V E := .inl (.inr (i,b,d))
def bit (i : V) : Key V E := .inr i

def channels (e : E) : Finset (Key V E) :=
  {vertex (G.l e) false, vertex (G.l e) true, vertex (G.r e) false, vertex (G.r e) true,
    edge e false false, edge e false true, edge e true false, edge e true true}

def localKeys (e : E) : Set (Key V E) := {k | match k with
  | .inr i | .inl (.inl (i,_)) => i ∈ G.ends e
  | .inl (.inr (i,_)) => i = e}

theorem separate (s : Finset E) (h : G.matching s) : (s : Set E).PairwiseDisjoint G.localKeys := by
  intro i hi j hj hij
  have hh := Set.disjoint_left.mp (h hi hj hij)
  apply Set.disjoint_left.mpr
  rintro ((⟨k,_⟩|⟨k,_⟩)|k) ha hb
  · exact hh ha hb
  · exact hij (Eq.trans (show k = i from ha).symm hb)
  exact hh ha hb

theorem eight (i : E) : (G.channels i).card = 8 := by
  simp [channels,vertex,edge,G.diff i]

def profile (i : E) : Set Ω :=
  (M.hit (bit (G.l i)) ∩ (M.hit (bit (G.r i)))ᶜ) ∪
  ((M.hit (bit (G.l i)))ᶜ ∩ M.hit (bit (G.r i)))

def motif (i : E) : Set Ω := G.profile M i ∩ (⋂ k ∈ G.channels i, M.hit k)

def orientations (i : E) : Set (Key V E) := {bit (G.l i),bit (G.r i)}

theorem profile_uses (i : E) : M.uses (G.orientations i) (G.profile M i) := by
  have hl := M.basic (show bit (G.l i) ∈ G.orientations i by simp [orientations])
  have hr := M.basic (show bit (G.r i) ∈ G.orientations i by simp [orientations])
  exact MeasurableSet.union (MeasurableSet.inter hl (MeasurableSet.compl hr))
    (MeasurableSet.inter (MeasurableSet.compl hl) hr)

theorem channels_use (i : E) : M.uses (G.channels i) (⋂ k ∈ G.channels i, M.hit k) :=
  MeasurableSet.biInter (G.channels i).countable_toSet fun _ hk => M.basic hk

theorem motif_uses (i : E) : M.uses (G.localKeys i) (G.motif M i) := by
  refine MeasurableSet.inter (M.widen (G.profile_uses M i) ?_)
    (M.widen (G.channels_use M i) ?_)
  · simp [Set.subset_def,orientations,localKeys,ends,bit]
  intro k hk
  simp only [channels,Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [localKeys,vertex,edge,ends]

variable [IsProbabilityMeasure μ]

def opposite (p q : ℝ) := p*(1-q)+(1-p)*q

theorem bias (p : ℝ) : opposite p p = 2*p*(1-p) := by unfold opposite;ring

theorem biased : opposite 0.9 0.9 = 0.18 ∧ opposite (1/2) (1/2) = 1/2 ∧
    opposite 0 0 = 0 := by norm_num [opposite]

theorem profile_mass (i : E) : μ.real (G.profile M i) =
    opposite (μ.real (M.hit (bit (G.l i)))) (μ.real (M.hit (bit (G.r i)))) := by
  have hh : Disjoint ({bit (G.l i)} : Set (Key V E)) {bit (G.r i)} := by
    simp [bit,G.diff i]
  have hl := M.basic (mem_singleton (bit (G.l i)))
  have hr := M.basic (mem_singleton (bit (G.r i)))
  have he := M.pair hl (MeasurableSet.compl hr) hh
  have he' := M.pair (MeasurableSet.compl hl) hr hh
  rw [profile, measureReal_union _ ((M.meas _).compl.inter (M.meas _)),he,he',
    measureReal_compl (M.meas _),measureReal_compl (M.meas _),measureReal_univ_eq_one]
  · rfl
  exact Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx.1)

omit [IsProbabilityMeasure μ] in
theorem motif_mass (i : E) : μ.real (G.motif M i) =
    μ.real (G.profile M i) * ∏ k ∈ G.channels i, μ.real (M.hit k) := by
  rw [motif, M.pair (G.profile_uses M i) (G.channels_use M i), M.all]
  simp [Set.disjoint_left,orientations,channels,bit,vertex,edge]

theorem independent (s : Finset E) (h : G.matching s) :
    μ.real (⋃ i ∈ s, G.motif M i) = 1 - ∏ i ∈ s, (1-μ.real (G.motif M i)) :=
  M.any _ _ _ (G.motif_uses M) (G.separate s h)

end RenewableSelfRevision.Hardware.Compatibility

