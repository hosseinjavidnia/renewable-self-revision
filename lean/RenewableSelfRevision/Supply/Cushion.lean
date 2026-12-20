import RenewableSelfRevision.Supply.Access
import RenewableSelfRevision.Supply.Reinsert

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X I J W : Type} [Preorder X] {F : Next X W} {p : W → ℝ} {a : ℝ}

def bump (δ : J → ℕ) (x : Store I J) : Store I J := ⟨x.mode,x.fill+δ⟩

theorem raise_store {x y : Store I J} (h : x ≤ y) :
    ∃ δ, bump δ x = y := by
  obtain ⟨i,f⟩ := x
  obtain ⟨j,g⟩ := y
  obtain ⟨he,hf⟩ := h
  change i = j at he
  subst j
  refine ⟨g-f,?_⟩
  simp only [bump,Store.mk.injEq,true_and]
  funext k
  exact Nat.add_sub_of_le (hf k)

def additive (F : Next (Store I J) W) :=
  ∀ x w y, F x w = some y → ∀ δ, F (bump δ x) w = some (bump δ y)

variable [Fintype W]

theorem larger (hp : ∀ w, 0 < p w) (g : X → X) (hg : Monotone g)
    (h : ∀ x w y, F x w = some y → F (g x) w = some (g y))
    (x : X) (n : ℕ) (y : X) :
    expand p F (test (fun z => x ≤ z)) n y ≤
      expand p F (test (fun z => g x ≤ z)) n (g y) := by
  induction n generalizing y with
  | zero => exact test_mono fun he => hg he
  | succ n ih =>
    rw [expand,expand]
    refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hp _).le
    cases he : F y w with
    | none => exact value_nonneg (expand_nonneg hp (test_nonneg _) n) _
    | some z =>
      rw [h _ _ _ he]
      exact ih z

namespace Design
variable (D : Design X W)

def coversExactly := ∀ B i, D.issued B i → installedAt D.entry D.step ((D.bin B).state i)

theorem exact_threshold (hp : ∀ w, 0 < p w) (ha : 0 ≤ a)
    (h : D.coversExactly ∨ ∀ x y, x ≤ y → ∀ n, D.tours p n x ≤ D.tours p n y) :
    (∃ B, a < D.rate p B) ↔ ∃ x n, installedAt D.entry D.step x ∧ 0 < n ∧ a^n < D.tours p n x := by
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨i,n,hi,hn,hh⟩ := (threshold (kernel_nn hp _) ha).mp hB
    have hg := (D.accessible hp _ _).mp hi
    have he := hh.trans_le (D.upper_entry hp B i n)
    rcases h with hx|hx
    · exact ⟨_,n,hx _ _ hg,hn,he⟩
    obtain ⟨x,hx',hxi⟩ := D.issued_covered hg
    exact ⟨x,n,hx',hn,he.trans_le (hx _ _ hxi _)⟩
  rintro ⟨x,n,hx,hn,hh⟩
  exact (D.cover hp ha).mpr ⟨x,n,⟨x,hx,le_rfl⟩,hn,hh⟩

theorem additive_tours (D : Design (Store I J) W) (hp : ∀ w, 0 < p w) (h : additive D.step)
    (x y : Store I J) (hle : x ≤ y) (n : ℕ) : D.tours p n x ≤ D.tours p n y := by
  obtain ⟨δ,rfl⟩ := raise_store hle
  apply larger hp (bump δ) ?_ (fun _ _ _ he => h _ _ _ he _) x n x
  exact fun _ _ hab => ⟨hab.1,fun j => Nat.add_le_add_right (hab.2 j) _⟩

end Design
namespace Restart
variable {D : Design X W} {T : Type} [Fintype T] (A : Restart D p T)

theorem nonreset (h : ∀ M i, 0 < (D.bin M).μ i) (M : ℕ) :
    A.build.quiet M = D.rate p M := by
  have he : {i | active (D.matrix p M) (D.bin M).μ i} = {i | active (D.matrix p M) 1 i} :=
    Set.ext fun i => iff_of_true ⟨i,h M i,.refl⟩ (full _ _)
  unfold Design.rate peak
  rw [he]
  rfl

theorem nonreset_sup (h : ∀ M i, 0 < (D.bin M).μ i) :
    A.build.d₀ = sSup (D.values p) := by
  rw [←D.equality A.pos,Family.d₀,Design.lossless,show A.build.quiet = D.rate p from
    funext (A.nonreset h)]

end Restart
end RenewableSelfRevision.Supply
