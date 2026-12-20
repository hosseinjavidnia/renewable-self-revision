import RenewableSelfRevision.Boundary.Transport

/-! The prefixes retain both the hidden state and the actual report
history. A physical rule sees the latter. The analyst may relax independently
at distinct pairs. Nonclosed families use an infimum. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open Finset
open scoped Classical

structure Prefix (A H X : Type*) [Fintype X] where
  read : X → H
  segment : X → A → Mass X
  terminal : X → ℝ

variable {A H X Y : Type*} [Fintype X] [Fintype Y]

namespace Prefix

def play (M : Prefix A H X) (π : ℕ → H → A) : ℕ → X → ℝ
  | 0, x => M.terminal x
  | n+1, x => (M.segment x (π n (M.read x))).avg (play M π n)

end Prefix

structure Family (P : Prefix A H X) (Q : Prefix A H Y) where
  choices : X → Y → A → A → Set (X → Y → ℝ)
  exists_plan : ∀ x y a b, (choices x y a b).Nonempty
  marginals : ∀ x y a b, choices x y a b ⊆ (P.segment x a).plans (Q.segment y b)

def family (P : Prefix A H X) (Q : Prefix A H Y) : Family P Q :=
  ⟨fun x y a b => (P.segment x a).plans (Q.segment y b),
    fun _ _ _ _ => ⟨_,Mass.product _ _⟩,fun _ _ _ _ => Set.Subset.rfl⟩

def actions (M : H → Menu A) (u v : H) : Menu (A × A) where
  allowed := ((M u).allowed ×ˢ (M v).allowed).filter (fun a => u=v → a.1=a.2)
  exists_action := by
    obtain ⟨a,ha⟩ := (M u).exists_action
    obtain ⟨b,hb⟩ := (M v).exists_action
    by_cases h : u = v
    · subst v
      exact ⟨(a,a),by simp [ha]⟩
    exact ⟨(a,b),by simp [ha,hb,h]⟩

def Causal (M : H → Menu A) (π : ℕ → H → A) := ∀ n u, π n u ∈ (M u).allowed

theorem Causal.common {M : H → Menu A} {π : ℕ → H → A} (h : Causal M π)
    (n : ℕ) (u v : H) : (π n u,π n v) ∈ (actions M u v).allowed :=
  mem_filter.mpr ⟨mem_product.mpr ⟨h n u,h n v⟩,congrArg (π n)⟩

namespace Family
variable {P : Prefix A H X} {Q : Prefix A H Y}
  (D : Family P Q) (M : H → Menu A) (W : X → Y → ℝ)
  {π : ℕ → H → A}

def rate (B : X → Y → ℝ) (x : X) (y : Y) (a : A × A) :=
  Mass.minimum (D.choices x y a.1 a.2) B

def bound : ℕ → X → Y → ℝ
  | 0 => W
  | n+1 => fun x y => (actions M (P.read x) (Q.read y)).best
      (D.rate (bound n) x y)

theorem certificate (hπ : Causal M π)
    (hW : ∀ x y, (P.terminal x + Q.terminal y)/2 ≤ W x y) (n : ℕ) (x : X) (y : Y) :
    (P.play π n x + Q.play π n y)/2 ≤ D.bound M W n x y := by
  induction n generalizing x y with
  | zero => exact hW x y
  | succ n ih =>
    rw [Prefix.play,Prefix.play,bound]
    refine le_trans ?_ ((actions M (P.read x) (Q.read y)).available
      (D.rate (D.bound M W n) x y) (hπ.common n _ _))
    apply Mass.lower (D.exists_plan x y _ _)
    intro γ hγ
    have hm := D.marginals x y _ _ hγ
    rw [←Mass.preserve hm]
    exact Mass.monotone hm ih

theorem initial (hπ : Causal M π)
    (hW : ∀ x y, (P.terminal x + Q.terminal y)/2 ≤ W x y)
    (μ : Mass X) (ν : Mass Y) (n : ℕ) {Γ : Set (X → Y → ℝ)} (hn : Γ.Nonempty)
    (hΓ : Γ ⊆ μ.plans ν) :
    (μ.avg (P.play π n) + ν.avg (Q.play π n))/2 ≤ Mass.minimum Γ (D.bound M W n) := by
  apply Mass.lower hn
  intro γ hγ
  rw [←Mass.preserve (hΓ hγ)]
  exact Mass.monotone (hΓ hγ) (D.certificate M W hπ hW n)

theorem private_seed {I : Type*} [Fintype I] (p : Mass I) (rule : I → ℕ → H → A)
    (hπ : ∀ i, Causal M (rule i)) (hW : ∀ x y, (P.terminal x + Q.terminal y)/2 ≤ W x y)
    (n : ℕ) (x : X) (y : Y) :
    p.avg (fun i => (P.play (rule i) n x + Q.play (rule i) n y)/2) ≤ D.bound M W n x y := by
  refine (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (D.certificate M W (hπ i) hW n x y) (p.nn i))).trans ?_
  rw [←sum_mul,p.total,one_mul]

end Family
end RenewableSelfRevision.Boundary
