import RenewableSelfRevision.Replacement.Distance
noncomputable section
namespace RenewableSelfRevision.Replacement
open Finset Real Report
open scoped Classical

variable {ι : Type*} [Fintype ι] {p : ℝ} {m : ℕ}

def productMass (p : ℝ) (s : Finset ι) :=
  p^s.card * (1-p)^(Fintype.card ι - s.card)

theorem product_total (p : ℝ) :
    ∑ s ∈ (Finset.univ : Finset ι).powerset, productMass p s = 1 := by
  rw [show (1:ℝ) = (p+(1-p))^Fintype.card ι by simp,add_pow]
  unfold productMass
  rw [sum_powerset_apply_card (fun i => p^i*(1-p)^(Fintype.card ι-i)),card_univ]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  ring

theorem product_tail (p : ℝ) (m : ℕ) :
    (∑ s ∈ (Finset.univ : Finset ι).powerset, if m ≤ s.card then productMass p s else 0)
      = tail (Fintype.card ι) m p := by
  unfold productMass tail
  rw [sum_powerset_apply_card (fun i => if m ≤ i then p^i*(1-p)^(Fintype.card ι-i) else 0),card_univ]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  split_ifs <;>simp [mass,mul_assoc]

theorem event (hp : p ∈ Set.Icc (0:ℝ) 1) (f : Finset ι → ℝ)
    (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1) (hs : ∀ s, 0 < f s → m ≤ s.card) :
    (∑ s ∈ (Finset.univ : Finset ι).powerset, productMass p s * f s) ≤ tail (Fintype.card ι) m p := by
  rw [←product_tail (ι:=ι)]
  refine sum_le_sum fun i _ => ?_
  have hi : 0 ≤ productMass p i := mul_nonneg (pow_nonneg hp.1 _)
    (pow_nonneg (sub_nonneg.mpr hp.2) _)
  split_ifs with h
  · exact mul_le_of_le_one_right hi (hf i).2
  exact mul_nonpos_of_nonneg_of_nonpos hi (le_of_not_gt (fun hf' => h (hs i hf')))

theorem tail_bounds {n : ℕ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    tail n m p ∈ Set.Icc (0:ℝ) 1 := by
  rw [←Fintype.card_fin n,← product_tail (ι:=Fin n),← product_total (ι:=Fin n) p]
  have hi (s : Finset (Fin n)) : 0 ≤ productMass p s := mul_nonneg (pow_nonneg hp.1 _)
    (pow_nonneg (sub_nonneg.mpr hp.2) _)
  exact ⟨sum_nonneg fun s _ => by split_ifs;exact hi s;exact le_rfl,
    sum_le_sum fun s _ => by split_ifs;exact le_rfl;exact hi s⟩

end RenewableSelfRevision.Replacement
