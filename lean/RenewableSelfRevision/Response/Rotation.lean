import RenewableSelfRevision.Response.HalfNormal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Ring.Fin

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical Fin.NatCast
namespace Cycles
open Assay MeasureTheory
variable {n : ℕ} [NeZero n]

/-- A word is the subset of positions whose paired observation was positive. -/
def shift (r : Fin n) (S : Finset (Fin n)) := S.map (Equiv.addRight (-r)).toEmbedding

theorem mem_shift (r i : Fin n) (S : Finset (Fin n)) :
    i ∈ shift r S ↔ r+i ∈ S := by
  simp [shift,mem_map_equiv,add_comm]

theorem unshift (r : Fin n) (S : Finset (Fin n)) : shift (-r) (shift r S) = S := by
  ext i
  simp [mem_shift]

def score (S : Finset (Fin n)) (k : ℕ) :=
  ∑ i ∈ range k, if (↑i : Fin n) ∈ S then (1:ℝ) else -2

def excess (S : Finset (Fin n)) (k : ℕ) := score S k - k/25

theorem split (S : Finset (Fin n)) (r k : ℕ) :
    excess S (r+k) = excess S r + excess (shift (↑r : Fin n) S) k := by
  unfold excess score
  rw [sum_range_add]
  simp only [mem_shift,Nat.cast_add]
  ring

theorem endpoint (S : Finset (Fin n)) :
    excess S n = 3*S.card-51*(n:ℝ)/25 := by
  have hh (i : Fin n) : (↑i.val : Fin n) = i := by ext;simp
  rw [excess,score,← Fin.sum_univ_eq_sum_range]
  simp_rw [hh]
  have he (i : Fin n) :
      (if i ∈ S then (1:ℝ) else -2) = 3*(if i ∈ S then 1 else 0)-2 := by
    split <;> norm_num
  simp_rw [he]
  rw [sum_sub_distrib,←mul_sum,sum_boole,
    show Finset.univ.filter (fun i => i ∈ S) = S by ext; simp]
  simp
  ring

def Lower (S : Finset (Fin n)) := ∀ k ≤ n, score S k ≤ k/25

theorem rotate (S : Finset (Fin n)) (he : excess S n = 0) :
    ∃ r : Fin n, Lower (shift r S) := by
  obtain ⟨r,hr,hmax⟩ := exists_max_image (range n) (excess S)
    (nonempty_range_iff.mpr (NeZero.ne _))
  refine ⟨(↑r : Fin n),fun k hk => sub_nonpos.mp ?_⟩
  change excess (shift (↑r : Fin n) S) k ≤ 0
  have h : excess S (r+k) ≤ excess S r := by
    by_cases hz : r+k < n
    · exact hmax _ (mem_range.mpr hz)
    have hq : r+k-n < n := by have := mem_range.mp hr; omega
    have hu := hmax _ (mem_range.mpr hq)
    have ht : shift (↑n : Fin n) S = S := by
      ext i
      simp [mem_shift]
    rw [show r+k = n+(r+k-n) by omega,split,he,ht,zero_add]
    exact hu
  rw [split] at h
  exact nonpos_of_add_le_right h

def good (n k : ℕ) [NeZero n] :=
  (powersetCard k (Finset.univ : Finset (Fin n))).filter Lower

theorem rotated_count {k : ℕ} (h : 25*k=17*n) : n.choose k ≤ n*(good n k).card := by
  let B := powersetCard k (Finset.univ : Finset (Fin n))
  let C := fun r : Fin n => (good n k).image (shift r)
  have hc : B ⊆ Finset.univ.biUnion C := by
    intro S hS
    have hs := (mem_powersetCard.mp hS).2
    have ha : (25:ℝ)*k = 17*n := by exact_mod_cast h
    obtain ⟨r,hr⟩ := rotate S (by rw [endpoint,hs];linarith)
    exact mem_biUnion.mpr ⟨-r,mem_univ _,mem_image.mpr ⟨shift r S,mem_filter.mpr
      ⟨by simp [shift,mem_powersetCard,hs],hr⟩,unshift r S⟩⟩
  have hh := (Finset.card_le_card hc).trans card_biUnion_le
  have hi : ∑ r : Fin n, (C r).card ≤ ∑ _ : Fin n, (good n k).card :=
    sum_le_sum (fun _ _ => card_image_le)
  simpa [B] using hh.trans hi


def cutoff (n : ℕ) := exp (-9*n/10000)

theorem no_cross (S : Finset (Fin n)) (h : Lower S)
    {k : ℕ} (hk : k ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    evidence (score S k) k z ≤ exp (n/1250) := by
  apply exp_le_exp.mpr
  have hh : (k : ℝ) ≤ n := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_left (h k hk) hz,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg (z-1/25))]

theorem smaller (n : ℕ) [NeZero n] : exp (n/1250) < 1 / cutoff n := by
  rw [cutoff,one_div,←exp_neg,exp_lt_exp]
  have hh : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  linarith

theorem neither (S : Finset (Fin n)) (h : Lower S)
    {k : ℕ} (hk : k ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    evidence (score S k) k (1/20) < 1/cutoff n ∧
    formula τ k (score S k) < 1/cutoff n := by
  letI := half_probability hτ
  refine ⟨(no_cross S h hk (by norm_num)).trans_lt (smaller n),?_⟩
  have hh : ∀ᵐ z ∂half τ, evidence (score S k) k z ≤ exp (n/1250) := by
    filter_upwards [half_nn τ] with z hz
    exact no_cross S h hk hz
  have hi : Integrable (evidence (score S k) k) (half τ) := by
    apply Integrable.of_bound (C:=exp (n/1250))
    · unfold evidence; fun_prop
    filter_upwards [hh] with z hz
    rwa [Real.norm_eq_abs,abs_of_pos (show 0 < evidence _ _ _ from exp_pos _)]
  rw [←integrated hτ (Nat.cast_nonneg _)]
  apply lt_of_le_of_lt _ (smaller n)
  simpa [integral_const,measureReal_univ_eq_one] using
    integral_mono_ae hi (integrable_const _) hh

theorem marks : ((7:ℝ)/10)*(1-0)+(3/10)*(-1-1) = 1/10 ∧
    ((7:ℝ)/10)*(1-1/10)^2+(3/10)*(-2-1/10)^2 > 1 := by norm_num


end Cycles
end RenewableSelfRevision.Response
