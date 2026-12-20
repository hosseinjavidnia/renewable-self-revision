import RenewableSelfRevision.Sparse.Reach

/-! Spectral radii of the actual principal matrices, including a zero
singleton. The two positive eigenvectors are assembled coherently over
all components, indexed by the vertex rather than by a representative. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Relation Finset Matrix
open scoped Classical ENNReal
variable {S : Type*} [Fintype S] (K : Matrix S S ℝ)

def radius (M : Matrix S S ℝ) [DecidableEq S] :=
  (spectralRadius ℂ (M.map Complex.ofReal)).toReal
def root (i : S) := radius (block K (component K i))

theorem root_nn (i : S) : 0 ≤ root K i := ENNReal.toReal_nonneg

variable {K} {i j : S}

theorem root_eq (h : j ∈ component K i) : root K j = root K i := by
  unfold root
  rw [component_eq h]

theorem irreducible_vectors [DecidableEq S] [Nonempty S] (nn : NN K)
    (hr : ∀ i j, reach K i j) :
    ∃ v l : S → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < l i) ∧
      K *ᵥ v = radius K • v ∧ l ᵥ* K = radius K • l := by
  by_cases h : ∃ i j, edge K i j
  · obtain ⟨r,v,l,hp,hv,hl,he,hf,_,_,hg⟩ :=
      Perron.Block.perron_frobenius K nn (block_live h hr) hr
    rw [radius,hg,ENNReal.toReal_ofReal hp.le]
    exact ⟨v,l,hv,hl,he,hf⟩
  have he : K = 0 := by
    ext i j
    exact le_antisymm (le_of_not_gt fun hh => h ⟨i,j,hh⟩) (nn i j)
  subst K
  exact ⟨1,1,fun _ => one_pos,fun _ => one_pos,by simp [radius,Matrix.map_zero _ Complex.ofReal_zero],
    by simp [radius,Matrix.map_zero _ Complex.ofReal_zero]⟩

theorem irreducible_positive [DecidableEq S] [Nonempty S] (nn : NN K)
    (hr : ∀ i j, reach K i j) (h : ∃ i j, edge K i j) : 0 < radius K := by
  obtain ⟨r,_,_,hp,_,_,_,_,_,_,hg⟩ := Perron.Block.perron_frobenius K nn (block_live h hr) hr
  rwa [radius,hg,ENNReal.toReal_ofReal hp.le]

theorem root_positive (nn : NN K) (h : j ∈ component K i) (hp : 0 < K i j) :
    0 < root K i := by
  letI : Nonempty (component K i) := ⟨⟨i,self_mem K i⟩⟩
  exact irreducible_positive (K:=block K (component K i)) (fun _ _ => nn _ _)
    (irreducible K i) ⟨⟨i,self_mem K i⟩,⟨j,h⟩,hp⟩

def rowSum (K : Matrix S S ℝ) (C : Set S) (v : S → ℝ) (i : S) :=
  ∑ j, if j ∈ C then K i j * v j else 0
def colSum (K : Matrix S S ℝ) (C : Set S) (l : S → ℝ) (j : S) :=
  ∑ i, if i ∈ C then l i * K i j else 0

theorem sum_over (C : Set S) (f : S → ℝ) :
    (∑ j, if j ∈ C then f j else 0) = ∑ j : C, f j.val := by
  rw [← sum_filter]
  exact sum_subtype _ (fun j => by simp) _

theorem vectors (nn : NN K) :
    ∃ v l : S → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < l i) ∧
      (∀ i, rowSum K (component K i) v i = root K i * v i) ∧
      (∀ i, colSum K (component K i) l i = root K i * l i) := by
  have h (C : Set S) (_h : ∃ i, C = component K i) :
      ∃ v l : S → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < l i) ∧
        ∀ i ∈ C, rowSum K C v i = root K i * v i ∧ colSum K C l i = root K i * l i := by
    obtain ⟨o,rfl⟩ := _h
    letI : Nonempty (component K o) := ⟨⟨o,self_mem K o⟩⟩
    obtain ⟨v,l,hv,hl,he,hf⟩ := irreducible_vectors (K:=block K (component K o))
      (fun _ _ => nn _ _) (irreducible K o)
    refine ⟨(fun i => if hi : i ∈ component K o then v ⟨i,hi⟩ else 1),
      (fun i => if hi : i ∈ component K o then l ⟨i,hi⟩ else 1),
      fun i => by dsimp only; split; exact hv _; exact one_pos,
      fun i => by dsimp only; split; exact hl _; exact one_pos,fun i hi => ?_⟩
    rw [rowSum,colSum,sum_over,sum_over,root_eq hi]
    simp only [dif_pos hi,dif_pos (Subtype.property _),Subtype.coe_eta]
    exact ⟨congrFun he ⟨i,hi⟩,congrFun hf ⟨i,hi⟩⟩
  choose v l hv hl he using h
  let p (i : S) : ∃ j, component K i = component K j := ⟨i,rfl⟩
  refine ⟨fun i => v _ (p i) i,fun i => l _ (p i) i,fun i => hv _ _ i,fun i => hl _ _ i,
    fun i => ?_,fun i => ?_⟩
  · rw [←(he _ (p i) i (self_mem K i)).1,rowSum,rowSum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ component K i
    · simp [hj,component_eq hj]
    simp [hj]
  · rw [←(he _ (p i) i (self_mem K i)).2,colSum,colSum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ component K i
    · simp [hj,component_eq hj]
    simp [hj]

end RenewableSelfRevision.Sparse
