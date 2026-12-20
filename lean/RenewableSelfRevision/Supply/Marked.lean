import RenewableSelfRevision.Supply.Frequency

/-! A physical mark on an edge, invariant under an increase in
prepaid stock, may be required arbitrarily many times. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Design
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X W : Type} [Preorder X] (D : Design X W) {x y : X} {w : List W}

theorem walk_lift {B : ℕ} {i j : (D.bin B).S} (h : Walk (D.bin B).move i w j)
    (hx : (D.bin B).state i ≤ x) :
    ∃ y, Walk D.step x w y ∧ (D.bin B).state j ≤ y := by
  induction h generalizing x with
  | nil => exact ⟨_,.nil _,hx⟩
  | cons he _ ih =>
    obtain ⟨z,hz,hz'⟩ := D.lift _ _ _ _ he _ hx
    obtain ⟨y,hy,hy'⟩ := ih hz'
    exact ⟨y,.cons hz hy,hy'⟩

theorem walk_replay (h : Walk D.step x w y) :
    ∀ᶠ B in atTop, ∀ i, x ≤ (D.bin B).state i →
      ∃ j, Walk (D.bin B).move i w j ∧ y ≤ (D.bin B).state j := by
  induction h with
  | nil => exact Eventually.of_forall fun _ i hi => ⟨_,.nil _,hi⟩
  | cons he _ ih =>
    filter_upwards [D.replay _ _ _ he,ih] with B he' ih'
    intro i hi
    obtain ⟨j,hj,hj'⟩ := he' i hi
    obtain ⟨k,hk,hk'⟩ := ih' j hj'
    exact ⟨k,.cons hj hk,hk'⟩

def many (m : W → ℝ) (B : ℕ) :=
  ∀ n : ℕ, ∃ i, 0 < (D.bin B).μ i ∧ ∃ v j, Walk (D.bin B).move i v j ∧ (n:ℝ) < score m v

theorem rebuild {m : W → ℝ} (hc : D.covered x)
    (h : Walk D.step x w y) (hle : x ≤ y) (hm : 0 < score m w) :
    ∀ᶠ B in atTop, D.many m B := by
  filter_upwards [D.reaches hc,D.walk_replay h] with B hr hw
  obtain ⟨i,⟨j,hj,hji⟩,hi⟩ := hr
  obtain ⟨v,hv⟩ := walked hji
  have hh (n : ℕ) : ∃ k, Walk (D.bin B).move i (List.replicate n w).flatten k ∧
      x ≤ (D.bin B).state k := by
    induction n with
    | zero => exact ⟨_,.nil _,hi⟩
    | succ n ih =>
      obtain ⟨k,hk,hk'⟩ := ih
      obtain ⟨l,hl,hl'⟩ := hw _ hk'
      rw [List.replicate_succ',List.flatten_append]
      exact ⟨l,by simpa using hk.append hl,hle.trans hl'⟩
  intro n
  obtain ⟨N,hN⟩ := exists_nat_gt (((n:ℝ)-score m v)/score m w)
  rw [div_lt_iff₀ hm] at hN
  obtain ⟨k,hk,_⟩ := hh N
  refine ⟨j,hj,_,k,hv.append hk,?_⟩
  rw [score_append,score_repeat]
  linarith

theorem marked [Fintype W] (m : W → ℝ) :
    (∃ B, D.many m B) ↔
      ∃ x w y, D.covered x ∧ Walk D.step x w y ∧ x ≤ y ∧ 0 < score m w := by
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨w,⟨_,i,hi,hw⟩,hm⟩ := (marks (m:=m) (A:={i | 0 < (D.bin B).μ i})
      (F:=(D.bin B).move)).mp hB
    obtain ⟨y,hy,hy'⟩ := D.walk_lift hw le_rfl
    exact ⟨_,w,y,D.issued_covered hi,hy,hy',hm⟩
  rintro ⟨_,_,_,hc,h,hle,hm⟩
  exact (D.rebuild hc h hle hm).exists

end RenewableSelfRevision.Supply.Design
