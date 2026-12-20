import RenewableSelfRevision.Renewal.Persistence

/-! A closed stochastic class can be taken irreducible. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Renewal Finset
open scoped Classical
variable {S : Type} [Fintype S] {K : S → S → ℝ} {μ : S → ℝ}

def follows (K : S → S → ℝ) (x y : S) :=
  Relation.ReflTransGen (fun i j => 0 < K i j) x y

structure Class (K : S → S → ℝ) (C : Set S) : Prop where
  closed : stochasticSet K C
  linked : ∀ i ∈ C, ∀ j ∈ C, follows K i j
  exists_state : C.Nonempty

theorem stays {C : Set S} (p : stochasticSet K C) {x y : S} (hx : x ∈ C)
    (hy : follows K x y) : y ∈ C := by
  induction hy with
  | refl => exact hx
  | tail _ e ih => exact (p _ ih).2 _ e

def futureSet (K : S → S → ℝ) (x : S) := univ.filter (follows K x)

theorem mem_future {x y : S} : y ∈ futureSet K x ↔ follows K x y := by
  simp [futureSet]

theorem descend {x y : S} (h : follows K x y) :
    futureSet K y ⊆ futureSet K x :=
  fun _ hz => mem_future.mpr (Relation.ReflTransGen.trans h (mem_future.mp hz))

theorem bottom {x : S} (K : S → S → ℝ) :
    ∃ b, follows K x b ∧ ∀ y, follows K b y → follows K y b := by
  obtain ⟨b,hb,hmin⟩ := (futureSet K x).exists_min_image
    (fun i => (futureSet K i).card) ⟨x, mem_future.mpr .refl⟩
  refine ⟨b,mem_future.mp hb,?_⟩
  intro y hy
  have he := eq_of_subset_of_card_le (descend hy)
    (hmin y (descend (mem_future.mp hb) (mem_future.mpr hy)))
  apply mem_future.mp
  rw [he]
  exact mem_future.mpr .refl

theorem positive_class (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x, ∑ y, K x y ≤ 1) :
    (0 < ∑ x, μ x * survival K x) ↔
      ∃ C : Set S, Class K C ∧ ∃ x ∈ C, reached μ K x := by
  constructor
  · intro h
    obtain ⟨A,p,x,hx,a,ha,e⟩ := reached_of_positive_limit hμ hK hs h
    obtain ⟨b,hb,hm⟩ := bottom (x:=x) K
    have ha' := stays p hx hb
    refine ⟨{y | follows K b y}, ⟨?_,?_,⟨b,Relation.ReflTransGen.refl⟩⟩,
      b,Relation.ReflTransGen.refl,a,ha,e.trans hb⟩
    · intro i hi
      have hi' : follows K b i := hi
      exact ⟨(p i (stays p ha' hi')).1, fun _ hj => Relation.ReflTransGen.tail hi' hj⟩
    · exact fun i hi _ hj => Relation.ReflTransGen.trans (hm i hi) hj
  · rintro ⟨C,p,hr⟩
    exact positive_limit_of_reached hμ hK hs ⟨C,p.closed,hr⟩

end RenewableSelfRevision.Counting
