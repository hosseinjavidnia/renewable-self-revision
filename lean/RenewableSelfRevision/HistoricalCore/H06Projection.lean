import RenewableSelfRevision.Learning.Damage
import RenewableSelfRevision.Boundary.Wait

/-! H06. Strong lumpability at each registered intervention. No claim
that an omitted mark is measurable on the projected trajectory. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Lump
open RenewableSelfRevision.Learning Set MeasureTheory MeasurableSpace NormedSpace
open scoped Classical

variable {S T : Type*} [Fintype S] [Fintype T]

def row (Q : Gen S) (x y : S) := Q (fun z => if z = y then 1 else 0) x
def lump (Q : Gen S) (p : S → T) (x : S) (y : T) :=
  ∑ z, if p z = y then row Q x z else 0

def projects (Q : Gen S) (R : Gen T) (p : S → T) := ∀ v, Q (v ∘ p) = (R v) ∘ p

variable (Q : Gen S) (p : S → T)

omit [Fintype T] in
theorem lump_eq (x : S) (y : T) :
    lump Q p x y = Q (fun z => if p z = y then 1 else 0) x := by
  let v : S → S → ℝ := fun i z => if p i = y then (if z = i then 1 else 0) else 0
  have he : (fun z => if p z = y then (1:ℝ) else 0) = ∑ i, v i := by
    funext z
    rw [Finset.sum_apply,Finset.sum_eq_single z]
    · simp [v]
    · intro i _ hi
      simp [v,Ne.symm hi]
    simp
  rw [he,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i = y
  · simp [v,h,row]
  rw [if_neg h,show v i = 0 by ext; simp [v,h],map_zero,Pi.zero_apply]

theorem expand (x : S) (v : T → ℝ) :
    Q (v ∘ p) x = ∑ y, lump Q p x y * v y := by
  let u := fun y : T => (fun z : S => if p z = y then (1:ℝ) else 0)
  have he : v ∘ p = ∑ y, v y • u y := by
    ext z
    simp [Finset.sum_apply,u]
  rw [he,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm,lump_eq]

theorem sufficient (hp : Function.Surjective p)
    (h : ∀ x x', p x = p x' → ∀ y, lump Q p x y = lump Q p x' y) :
    ∃ R : Gen T, projects Q R p ∧ ∀ x y, row R (p x) y = lump Q p x y := by
  obtain ⟨pick,hr⟩ := hp.hasRightInverse
  let R : Gen T := LinearMap.toContinuousLinearMap {
    toFun := fun v => (Q (v ∘ p)) ∘ pick
    map_add' := by
      intro v w
      rw [show (v+w) ∘ p = (v ∘ p) + (w ∘ p) by rfl,map_add];rfl
    map_smul' := by
      intro a v
      rw [show (a • v) ∘ p = a • (v ∘ p) by rfl,map_smul];rfl }
  have hR : projects Q R p := by
    intro v
    funext x
    change Q (v ∘ p) x = Q (v ∘ p) (pick (p x))
    rw [expand,expand]
    exact Finset.sum_congr rfl (fun y _ => by rw [h _ _ (hr (p x)) y])
  refine ⟨R,hR,?_⟩
  intro x y
  rw [lump_eq]
  exact (congrFun (hR (fun w => if w = y then 1 else 0)) x).symm

theorem generator {R : Gen T} (hp : Function.Surjective p) (h : projects Q R p)
    (hn : ∀ x y, x ≠ y → 0 ≤ row Q x y) (hc : Q 1 = 0) :
    (∀ x y, x ≠ y → 0 ≤ row R x y) ∧ R 1 = 0 := by
  constructor
  · intro x y hxy
    obtain ⟨z,rfl⟩ := hp x
    have he : row R (p z) y = lump Q p z y := by
      rw [lump_eq]
      exact (congrFun (h (fun w => if w = y then 1 else 0)) z).symm
    rw [he]
    apply Finset.sum_nonneg
    intro i _
    split
    · exact hn _ _ (by rintro rfl; contradiction)
    exact le_rfl
  ext x
  obtain ⟨z,rfl⟩ := hp x
  exact (congrFun (h 1) z).symm.trans (congrFun hc z)

variable {Q p} {R : Gen T}

theorem intertwines (h : projects Q R p) (t : ℝ) :
    projects (exp ℝ (t • Q)) (exp ℝ (t • R)) p := by
  have powMap (n : ℕ) : projects ((t • Q)^n) ((t • R)^n) p := by
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ih v,h]
      rfl
  intro v
  funext x
  let A : Gen S →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj x).comp (ContinuousLinearMap.apply ℝ (S → ℝ) (v ∘ p))
  let B : Gen T →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (p x)).comp (ContinuousLinearMap.apply ℝ (T → ℝ) v)
  have ha := (exp_series_hasSum_exp' (𝕂:=ℝ) (t • Q)).mapL A
  have hb := (exp_series_hasSum_exp' (𝕂:=ℝ) (t • R)).mapL B
  have hpow (n : ℕ) : A ((t • Q)^n) = B ((t • R)^n) := congrFun (powMap n v) x
  simp only [map_smul,hpow] at ha hb
  exact ha.unique hb

/-- Backward finite-dimensional law evaluated at the starting state.
The list uses successive time increments and accepted coarse states. -/
def events (Q : Gen S) (p : S → T) : List (ℝ × Set T) → S → ℝ
  | [] => 1
  | (t,U)::L => exp ℝ (t • Q) (fun x => if p x ∈ U then events Q p L x else 0)

theorem cylinder (h : projects Q R p) (L : List (ℝ × Set T)) :
    events Q p L = events R id L ∘ p := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨t,U⟩ := a
    rw [events,events,ih]
    exact intertwines h t (fun y => if y ∈ U then events R id l y else 0)

theorem initial (h : projects Q R p) (L : List (ℝ × Set T))
    {a : S → ℝ} {b : T → ℝ} (hi : ∀ v : T → ℝ, ∑ i, a i * v (p i) = ∑ j, b j * v j) :
    ∑ i, a i * events Q p L i = ∑ j, b j * events R id L j := by
  rw [cylinder h L]
  exact hi _


variable {I : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]

def rect (L : List (I × Set T)) : Set (I → T) :=
  {z | ∀ w ∈ L, z w.1 ∈ w.2}

theorem generate :
    (inferInstance : MeasurableSpace (I → T)) = generateFrom (range (rect (I:=I) (T:=T))) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    apply measurable_iff_comap_le.mp
    intro s _
    apply measurableSet_generateFrom
    exact ⟨[(i,s)],by ext; simp [rect]⟩
  apply generateFrom_le
  rintro _ ⟨L,rfl⟩
  induction L with
  | nil => simp [rect]
  | cons a L ih =>
    rw [show rect (a::L) = (fun z : I → T => z a.1) ⁻¹' a.2 ∩ rect L by
      ext z; simp [rect]]
    exact ((toFinite _).measurableSet.preimage (measurable_pi_apply a.1)).inter ih

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
theorem system : IsPiSystem (range (rect (I:=I) (T:=T))) := by
  rintro _ ⟨L,rfl⟩ _ ⟨K,rfl⟩ _
  refine ⟨L++K,?_⟩
  ext z
  simp only [rect,mem_setOf_eq,mem_inter_iff,List.mem_append]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi),fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

/-- On the coordinate σ-field, the Markov cylinder formula on every
finite observation schedule determines the cut-response path measure.
The protocol orders the queried times and translates to successive gaps. -/
theorem law (h : projects Q R p) {a : S → ℝ} {b : T → ℝ}
    (hi : ∀ v : T → ℝ, ∑ i, a i * v (p i) = ∑ j, b j * v j)
    (protocol : List (I × Set T) → List (ℝ × Set T))
    {μ ν : Measure (I → T)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (fine : ∀ L, μ.real (rect L) = ∑ i, a i * events Q p (protocol L) i)
    (coarse : ∀ L, ν.real (rect L) = ∑ j, b j * events R id (protocol L) j) : μ = ν := by
  apply ext_of_generate_finite _ generate system _ (by simp)
  rintro _ ⟨L,rfl⟩
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((fine L).trans ((initial h _ hi).trans (coarse L).symm))

end RenewableSelfRevision.HistoricalCore.Lump
