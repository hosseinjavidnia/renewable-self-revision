import RenewableSelfRevision.Ensemble.Sites

open Real Set MeasureTheory Finset
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Bearing
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The wet hardware can include copying and bond randomness beyond
the first-layer hits. Only independence of the site pattern is needed. -/
structure Feed (C : Collar V) (M : Marks V μ) (x y a z : ℝ) (L : Set Ω) : Prop where
  hx : 0 < x
  hy : 0 < y
  ha : 0 < a
  hz : z ∈ Set.Ioc (0:ℝ) 1
  primary : ∀ j ∈ ({C.port,C.outer}:Finset V), μ.real (M.hit j) ∈ Set.Icc (a*x) x
  line : ∀ j ∈ C.sites \ {C.port,C.outer}, μ.real (M.hit j) ∈ Set.Icc (a*y) y
  absent : ∀ j ∈ C.sites, z ≤ 1-μ.real (M.hit j)
  layout : ∀ U, M.uses (C.sites:Set V) U → μ.real (L ∩ U) = μ.real L*μ.real U

namespace Feed
variable {C : Collar V} {M : Marks V μ} {x y a z : ℝ} {L : Set Ω} (H : Feed C M x y a z L)
    {m d : ℕ}

def ends (C : Collar V) : Finset V := {C.port,C.outer}

def lineSites (C : Collar V) := C.sites \ ends C

def path (C : Collar V) (M : Marks V μ) (n : ℕ) :=
  (⋂ j ∈ ends C, M.hit j) ∩ M.needed (lineSites C) n

theorem ends_two (C : Collar V) : (ends C).card = 2 := by
  simp [ends,C.separate.symm]

theorem present (C : Collar V) : ends C ⊆ C.sites := by
  exact Finset.insert_subset C.aperture (singleton_subset_iff.mpr C.edge)

theorem distinct (C : Collar V) : Disjoint (ends C : Set V) (lineSites C : Set V) :=
  Set.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h

omit [IsProbabilityMeasure μ] in
theorem supported (C : Collar V) (M : Marks V μ) (n : ℕ) :
    M.uses (C.sites:Set V) (path C M n) := by
  have he : M.uses (ends C:Set V) (⋂ j ∈ ends C, M.hit j) :=
    MeasurableSet.biInter (ends C).countable_toSet fun _ hj => M.basic hj
  exact MeasurableSet.inter (M.widen he (present C))
    (M.widen (M.supported (lineSites C) n) sdiff_subset)

include H

omit [IsProbabilityMeasure μ] in
theorem cap (hm : C.sites.card ≤ m) (n : ℕ) :
    μ.real (L ∩ path C M n) ≤ μ.real L*((m.choose n:ℝ)*(x^2*y^n)) := by
  have he : M.uses (ends C:Set V) (⋂ j ∈ ends C, M.hit j) :=
    MeasurableSet.biInter (ends C).countable_toSet fun _ hj => M.basic hj
  rw [H.layout _ (supported ..),path,M.pair he
    (M.supported (lineSites C) n) (distinct C),M.all]
  have he : ∏ i ∈ ends C, μ.real (M.hit i) ≤ x^2 := by
    rw [←ends_two C,←prod_const]
    exact prod_le_prod (fun _ _ => measureReal_nonneg) fun i hi => (H.primary i hi).2
  have hu := M.upper_cells ((card_le_card (show lineSites C ⊆ C.sites from sdiff_subset)).trans hm)
    n H.hy.le (fun i hi => (H.line i hi).2)
  exact mul_le_mul_of_nonneg_left ((mul_le_mul he hu measureReal_nonneg (sq_nonneg _)).trans_eq
    (by ring)) measureReal_nonneg

omit H in
theorem identifies {S : Finset V} (h : C.gap d)
    (r : C.link S) : ends C ⊆ S ∧ d+1 ≤ S.card := by
  obtain ⟨p,hp⟩ := r
  exact ⟨Finset.insert_subset (hp _ p.end_mem_support)
    (singleton_subset_iff.mpr (hp _ p.start_mem_support)),C.count h .signal ⟨p,hp⟩⟩

omit H [IsProbabilityMeasure μ] in
theorem necessary {n : ℕ} (ω : Ω)
    (he : ends C ⊆ retained C M ω) (hh : n+2 ≤ (retained C M ω).card) :
    ω ∈ path C M n := by
  have h : n ≤ (retained C M ω \ ends C).card := by
    rw [card_sdiff_of_subset he,ends_two];omega
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq h
  refine ⟨mem_iInter.mpr fun j => mem_iInter.mpr fun hj => (mem_filter.mp (he hj)).2,
    mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,?_⟩⟩⟩
  · intro j hj
    have hu := mem_sdiff.mp (hs hj)
    exact mem_sdiff.mpr ⟨(mem_filter.mp hu.1).1,hu.2⟩
  exact mem_iInter.mpr fun j => mem_iInter.mpr fun hj =>
    (mem_filter.mp (mem_sdiff.mp (hs hj)).1).2

def lip : Need → ℕ
  | .blind => 1
  | _ => 2

def extra (d : ℕ) : Need → ℕ
  | .signal => d-1
  | .renew => d
  | _ => 0

def hardware (L : Set Ω) : Need → Set Ω
  | .signal | .renew => L
  | _ => Set.univ

omit H in
theorem sizes (h : C.gap d) (hd : 1 ≤ d) (p : C.graph.Walk C.outer C.port)
    (hp : p.length = d) (e : Need) :
    (C.sitesFor p e ∩ ends C).card = lip e ∧
    (C.sitesFor p e \ ends C).card = extra d e := by
  obtain ⟨_,_,hc,he⟩ := C.enough h p hp e
  have hw : (C.sitesFor p e ∩ ends C).card = lip e := by
    cases e with
    | blind => rw [Finset.inter_eq_left.mpr (by simp [Collar.sitesFor,ends]),hc]; rfl
    | arrest =>
      rw [Finset.inter_eq_right.mpr (show ends C ⊆ _ from Finset.insert_subset he.1 (singleton_subset_iff.mpr he.2)),ends_two]
      rfl
    | signal =>
      rw [Finset.inter_eq_right.mpr (identifies h he).1,ends_two]
      rfl
    | renew =>
      rw [Finset.inter_eq_right.mpr (identifies h he.1).1,ends_two]
      rfl
  refine ⟨hw,?_⟩
  have hu := card_sdiff_add_card_inter (C.sitesFor p e) (ends C)
  rw [hc,hw] at hu
  cases e <;> simp only [grains,lip,extra] at * <;> omega

theorem sufficient (hm : C.sites.card ≤ m) (h : C.gap d) (hd : 1 ≤ d)
    (p : C.graph.Walk C.outer C.port) (hp : p.length = d) (e : Need) :
    μ.real (hardware L e)*(a^(grains d e)*z^m)*(x^lip e*y^extra d e) ≤
      μ.real (hardware L e ∩ M.pattern C.sites (C.sitesFor p e)) := by
  let S := C.sitesFor p e
  obtain ⟨_,hs,hc,_⟩ := C.enough h p hp e
  obtain ⟨hj,hk⟩ := sizes h hd p hp e
  have hb : M.uses (C.sites:Set V) (M.pattern C.sites S) :=
    MeasurableSet.inter
      (MeasurableSet.biInter S.countable_toSet fun _ hj => M.basic (hs hj))
      (MeasurableSet.compl (MeasurableSet.biUnion (C.sites \ S).countable_toSet
        fun _ hj => M.basic (mem_sdiff.mp hj).1))
  have hl : μ.real (hardware L e ∩ M.pattern C.sites S) =
      μ.real (hardware L e) * μ.real (M.pattern C.sites S) := by
    cases e <;> first | exact H.layout _ hb | simp [hardware,measureReal_univ_eq_one]
  rw [hl,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have ha := H.ha.le
  have hx := H.hx.le
  have hy := H.hy.le
  have h₁ : (a*x)^lip e ≤ ∏ i ∈ S ∩ ends C, μ.real (M.hit i) := by
    rw [←hj,←prod_const]
    exact prod_le_prod (fun _ _ => by positivity) fun j h => (H.primary j (mem_inter.mp h).2).1
  have h₂ : (a*y)^extra d e ≤ ∏ i ∈ S \ ends C, μ.real (M.hit i) := by
    rw [←hk,←prod_const]
    exact prod_le_prod (fun _ _ => by positivity) fun j h => (H.line j
      (mem_sdiff.mpr ⟨hs (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)).1
  have h₃ : z^m ≤ ∏ i ∈ C.sites \ S, (1-μ.real (M.hit i)) := by
    refine (pow_le_pow_of_le_one H.hz.1.le H.hz.2
      ((card_le_card (show C.sites \ S ⊆ C.sites from sdiff_subset)).trans hm)).trans ?_
    rw [←prod_const]
    exact prod_le_prod (fun _ _ => H.hz.1.le) fun j h => H.absent j (mem_sdiff.mp h).1
  have hs' : grains d e = lip e + extra d e := by cases e <;> simp [grains,lip,extra] <;> omega
  rw [M.exact_pattern,←prod_inter_mul_prod_diff S (ends C),hs',pow_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul h₁ h₂ (by positivity)
    (by positivity)) h₃ (pow_nonneg H.hz.1.le _) (by positivity))
  rw [mul_pow,mul_pow]
  ring

theorem untyped : Feed C M x y a z Set.univ := by
  refine ⟨H.hx,H.hy,H.ha,H.hz,H.primary,H.line,H.absent,fun _ _ => ?_⟩
  simp [measureReal_univ_eq_one]

theorem upper (hm : C.sites.card ≤ m) (h : C.gap d) (hd : 1 ≤ d) (e : Need) :
    μ.real (hardware L e ∩ Sites.enabled C M e) ≤
      μ.real (hardware L e)*((m.choose (extra d e):ℝ)*(x^lip e*y^extra d e)) := by
  cases e with
  | blind =>
    simp only [hardware,lip,extra,measureReal_univ_eq_one,Set.univ_inter,
      Nat.choose_zero_right,Nat.cast_one,pow_zero,pow_one,one_mul,mul_one]
    exact (measureReal_mono (show Sites.enabled C M .blind ⊆ M.hit C.port from
      fun _ h => (mem_filter.mp h).2)).trans (H.primary C.port (by simp)).2
  | arrest =>
    refine (measureReal_mono (Set.inter_subset_inter (Set.Subset.refl _)
      (show Sites.enabled C M .arrest ⊆ path C M 0 from ?_))).trans (H.untyped.cap hm _)
    intro ω hω
    exact necessary _ (Finset.insert_subset hω.1 (singleton_subset_iff.mpr hω.2))
      (C.count h .arrest hω)
  | signal =>
    refine (measureReal_mono (Set.inter_subset_inter (Set.Subset.refl _)
      (show Sites.enabled C M .signal ⊆ path C M (d-1) from ?_))).trans (H.cap hm _)
    intro ω hω
    obtain ⟨he,hc⟩ := identifies h (S:=retained C M ω) hω
    exact necessary _ he (by omega)
  | renew =>
    refine (measureReal_mono (Set.inter_subset_inter (Set.Subset.refl _)
      (show Sites.enabled C M .renew ⊆ path C M d from ?_))).trans (H.cap hm _)
    intro ω hω
    exact necessary _ (identifies h (S:=retained C M ω) hω.1).1 (C.count h .renew hω)

end Feed
end RenewableSelfRevision.Ensemble
