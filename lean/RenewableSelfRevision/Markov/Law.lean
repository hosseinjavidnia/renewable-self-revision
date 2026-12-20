import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite Markov additive process with distinct edge labels. A row may
contain impossible actions (weight zero), including for padding. Periodic
chains and parallel edges require no modifications. The centred equation
will be solved by an anchored inverse before assuming stationarity.
-/
noncomputable section
namespace RenewableSelfRevision.Markov
open Finset
open scoped InnerProductSpace

structure Law (S A : Type*) [Fintype A] where
  dest : S → A → S
  p : S → A → ℝ
  nn : ∀ i a, 0 ≤ p i a
  total : ∀ i, ∑ a, p i a = 1
  reach : ∀ i j, Relation.ReflTransGen (fun x y => ∃ a, 0 < p x a ∧ dest x a = y) i j

namespace Law
variable {S A : Type*} [Fintype A] (Q : Law S A)

def avg (u : S → ℝ) (i : S) := ∑ a, Q.p i a * u (Q.dest i a)

theorem const_avg (c : ℝ) (i : S) : Q.avg (fun _ => c) i = c := by
  rw [avg, ← sum_mul,Q.total,one_mul]

theorem avg_mono {u v : S → ℝ} (h : ∀ j, u j ≤ v j) (i : S) : Q.avg u i ≤ Q.avg v i :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _) (Q.nn _ a)

theorem avg_upper {u : S → ℝ} {M : ℝ} (h : ∀ j, u j ≤ M) (i : S) : Q.avg u i ≤ M :=
  (Q.avg_mono (v := fun _ => M) h i).trans_eq (Q.const_avg M i)

theorem avg_lower {u : S → ℝ} {m : ℝ} (h : ∀ j, m ≤ u j) (i : S) : m ≤ Q.avg u i :=
  (Q.const_avg m i).symm.trans_le (Q.avg_mono (u := fun _ => m) h i)

theorem propagate_min {u : S → ℝ} {m : ℝ} (lo : ∀ j, m ≤ u j)
    (le : ∀ j, Q.avg u j ≤ u j) {i : S} (hi : u i = m) (j : S) : u j = m := by
  induction Q.reach i j with
  | refl => exact hi
  | @tail x y _ hop hx =>
    obtain ⟨a,ha,rfl⟩ := hop
    have e : (∑ l, Q.p x l * (u (Q.dest x l) - m)) = 0 := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,Q.total,one_mul]
      exact sub_eq_zero.mpr (le_antisymm ((le x).trans_eq hx) (Q.avg_lower lo x))
    have z := (sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (Q.nn x l) (sub_nonneg.mpr (lo _)))).mp e a (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ha.ne')

def anchor (o : S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun u i := u i - Q.avg u i + u o
  map_add' u v := by
    funext i
    simp only [Pi.add_apply,avg,mul_add,sum_add_distrib]
    ring
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,avg,mul_add,mul_sub,mul_sum]
    simp_rw [mul_left_comm c]

theorem anchor_eq (o : S) (u : S → ℝ) (i : S) :
    Q.anchor o u i = u i - Q.avg u i + u o := rfl

variable [Fintype S]

theorem anchor_nonneg (o : S) (u : S → ℝ) (h : ∀ i, 0 ≤ Q.anchor o u i) :
    0 ≤ u o := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ u ⟨o,mem_univ o⟩
  have hh := h i
  rw [anchor_eq] at hh
  linarith [Q.avg_lower (fun j => hi j (mem_univ _)) i]

theorem anchor_vanish (o : S) (u : S → ℝ) (h : ∀ i, 0 ≤ Q.anchor o u i)
    (hz : u o = 0) : u = 0 := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ u ⟨o,mem_univ o⟩
  have le (x : S) : Q.avg u x ≤ u x := by
    have hx := h x
    rw [anchor_eq,hz] at hx
    linarith
  have eq := Q.propagate_min (m := u i) (fun j => hi j (mem_univ _)) le (i := i) rfl
  funext j
  exact (eq j).trans ((eq o).symm.trans hz)

theorem anchor_bijective (o : S) : Function.Bijective (Q.anchor o) := by
  suffices hi : Function.Injective (Q.anchor o) from ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u h
  have lo : ∀ i, 0 ≤ Q.anchor o u i := by simp [h]
  have hi : ∀ i, 0 ≤ Q.anchor o (-u) i := by simp [h]
  exact Q.anchor_vanish o u lo (le_antisymm
    (neg_nonneg.mp (Q.anchor_nonneg o (-u) hi)) (Q.anchor_nonneg o u lo))

end Law
end RenewableSelfRevision.Markov
