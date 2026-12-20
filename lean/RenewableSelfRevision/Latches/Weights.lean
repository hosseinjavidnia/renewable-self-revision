import RenewableSelfRevision.Latches.Rank

noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
variable {S : Type*} [Fintype S] {p : Rates} {α β C t M : ℝ}

def coeff (p : Rates) (i : Fin 4) := max 0 (decline p i)
def baseMass (p : Rates) := ∑ i, coeff p i

theorem clip {x y e : ℝ} (h : |x-y| ≤ e) : |max 0 x - max 0 y| ≤ e := by
  have he := (abs_nonneg _).trans h
  rw [abs_le] at h ⊢
  rw [max_def,max_def]
  split <;> split <;> constructor <;> linarith

theorem short_bound {B L : Fin 4 → ℝ} (ht : 0 < t)
    (hb : ∀ i, |B i-start p i+t*decline p i| ≤ C*t^2)
    (hl : ∀ i, 0 ≤ B i-L i ∧ B i-L i ≤ t^2) :
    ∑ i, |t*coeff p i - shortfall (start p) L i| ≤ 4*((C+1)*t^2) := by
  have hh (i : Fin 4) : |t*coeff p i - shortfall (start p) L i| ≤ (C+1)*t^2 := by
    rw [coeff,shortfall,mul_max_of_nonneg _ _ ht.le,mul_zero]
    apply clip
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hb i)).1,(abs_le.mp (hb i)).2,(hl i).1,(hl i).2,
      sq_nonneg t]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hh i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h

theorem mass_pos (hu : Urgent p) (hW : 0 ≤ p.W) : 0 < baseMass p := by
  have ha := (urgent_coefficients hu hW).1
  exact Finset.sum_pos' (fun i _ => le_max_left _ _)
    ⟨0, Finset.mem_univ _, lt_max_of_lt_right ha⟩

theorem total_error {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    {q : Fin 4 → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : 0 < baseMass p)
    (hδ : ∑ i, |t*coeff p i - q i| ≤ 4*((C+1)*t^2))
    (hs : 4*(C+1)*t < baseMass p) : 0 < ∑ i, q i ∧
    ∑ i, |weights u (coeff p) i - weights u q i| ≤ 8*(C+1)/baseMass p*t := by
  have hw : ∑ i, t * coeff p i = t * baseMass p := (Finset.mul_sum ..).symm
  have ha : |t*baseMass p-∑ i,q i| ≤ 4*((C+1)*t^2) := by
    rw [←hw,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans hδ
  have hq' : 0 < ∑ i,q i := by
    linarith [(abs_le.mp ha).2,mul_lt_mul_of_pos_left hs ht]
  have hz : (weights u (fun i => t*coeff p i)) = weights u (coeff p) := by
    ext i
    rw [weights,weights,hw,←baseMass]
    field_simp
  have hj := normalized_error hq (hw.symm ▸ mul_pos ht hp) hq' hu.1 hu.2
    (by simp : |u-u| ≤ 0) hδ
  rw [hz,hw,zero_add] at hj
  exact ⟨hq',hj.trans_eq (by field_simp; ring)⟩

theorem active_set {B L : Fin 4 → ℝ} (hu : Urgent p) (hW : 0 ≤ p.W)
    (ht : 0 < t) (hb : ∀ i, |B i-start p i+t*decline p i| ≤ C*t^2)
    (hl : ∀ i, 0 ≤ B i-L i ∧ B i-L i ≤ t^2)
    (hs : ∀ i, (C+1)*t < |decline p i|) :
    let q := shortfall (start p) L
    0 < q 0 ∧ 0 < q 1 ∧ q 2 = 0 ∧ 0 < q 3 := by
  have hd (i : Fin 4) (h : 0 < decline p i) : 0 < shortfall (start p) L i := by
    have hh := hs i
    rw [abs_of_pos h] at hh
    apply lt_max_of_lt_right
    linarith [(abs_le.mp (hb i)).2,(hl i).1,mul_lt_mul_of_pos_right hh ht,sq_nonneg t]
  obtain ⟨hw,_,h1,h2,h3⟩ := urgent_coefficients hu hW
  refine ⟨hd 0 hw,hd 1 h1, max_eq_left ?_,hd 3 h3⟩
  have hh := hs 2
  rw [abs_of_neg h2] at hh
  linarith [(abs_le.mp (hb 2)).1,(hl 2).2,mul_lt_mul_of_pos_right hh ht]

end RenewableSelfRevision.Latches
