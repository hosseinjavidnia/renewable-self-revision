import RenewableSelfRevision.WitnessAudit.Bound

noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Graph
open Finset MeasureTheory Real
open scoped Classical
variable {S : Type} [Fintype S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {m k : ℕ}

theorem estimate (hm : 1 < m) (hk : k+k ≤ m)
    (hu : p ≤ 1) (hl : 4*log m/m ≤ p) :
    (m.choose k:ℝ) * (1-p)^(k*(m-k)) ≤ ((m:ℝ)⁻¹)^k := by
  have hn : (1:ℝ) < m := by exact_mod_cast hm
  have ht := zero_lt_one.trans hn
  have hl' := (div_le_iff₀ ht).mp hl
  have hp : 0 ≤ p := le_trans (div_nonneg (mul_nonneg (by norm_num)
    (log_nonneg hn.le)) ht.le) hl
  have hx : (k:ℝ)+k ≤ m := by exact_mod_cast hk
  have ha : (1-p)^(m-k) ≤ exp (-p)^(m-k) :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) _
  have hb : exp (-p)^(m-k) ≤ exp (-(log m + log m)) := by
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_sub (by omega : k ≤ m)]
    nlinarith [mul_le_mul_of_nonneg_left hx hp]
  rw [Nat.mul_comm k,pow_mul]
  have hc : (m.choose k:ℝ) ≤ (m:ℝ)^k := by exact_mod_cast Nat.choose_le_pow m k
  refine le_trans (mul_le_mul hc (pow_le_pow_left₀
    (pow_nonneg (sub_nonneg.mpr hu) _) (ha.trans hb) k)
    (by have := sub_nonneg.mpr hu; positivity) (by positivity)) ?_
  rw [exp_neg, exp_add,exp_log ht,←mul_pow]
  exact le_of_eq (by field_simp)

theorem series (hm : 1 < m) (n : ℕ) :
    (∑ k ∈ range n, ((m:ℝ)⁻¹)^(k+1)) ≤ 1/(m-1) := by
  have hn : (1:ℝ) < m := by exact_mod_cast hm
  have h : (0:ℝ) < m := by linarith
  induction n with
  | zero => rw [sum_range_zero]; exact one_div_nonneg.mpr (by linarith)
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ _ (_+1), ← sum_mul,zero_add,pow_one]
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ih
      (inv_nonneg.mpr h.le)) _) ?_
    have : (0:ℝ) < m - 1 := by linarith
    exact le_of_eq (by field_simp; ring)

def closed (E : Ω → S → S → Prop) (A : Finset S) : Set Ω :=
  {w | ∀ i ∈ A, ∀ j ∉ A, ¬E w i j}

def bad (E : Ω → S → S → Prop) : Set Ω :=
  ⋃ k ∈ range (Fintype.card S / 2),
    ⋃ A ∈ powersetCard (k+1) (univ : Finset S), (closed E A ∪ closed E Aᶜ)

variable {E : Ω → S → S → Prop}

omit [MeasurableSpace Ω] in
theorem connected {w : Ω} (h : w ∉ bad E) (x y : S) :
    Relation.ReflTransGen (E w) x y := by
  by_contra ht
  let A := univ.filter (Relation.ReflTransGen (E w) x)
  have hc : w ∈ closed E A := by
    intro i hi j hj hij
    exact hj (mem_filter.mpr ⟨mem_univ _,.tail (mem_filter.mp hi).2 hij⟩)
  have hx : x ∈ A := mem_filter.mpr ⟨mem_univ _,.refl⟩
  have hy : y ∈ Aᶜ := mem_compl.mpr (fun he => ht (mem_filter.mp he).2)
  have hn := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  have hp := card_pos.mpr (show Aᶜ.Nonempty from ⟨y,hy⟩)
  apply h
  unfold bad
  have he := card_compl A
  by_cases hu : A.card ≤ Fintype.card S / 2
  · exact Set.mem_biUnion (mem_range.mpr (show A.card-1 < Fintype.card S/2 by omega))
      (Set.mem_biUnion (mem_powersetCard.mpr ⟨subset_univ A,by omega⟩) (Or.inl hc))
  · exact Set.mem_biUnion (mem_range.mpr (show Aᶜ.card-1 < Fintype.card S/2 by omega))
      (Set.mem_biUnion (mem_powersetCard.mpr ⟨subset_univ Aᶜ,by omega⟩) (Or.inr (by rwa [compl_compl])))

theorem rare (hm : 1 < Fintype.card S) (hu : p ≤ 1)
    (hl : 4*log (Fintype.card S)/Fintype.card S ≤ p)
    (law : ∀ A, μ.real (closed E A) = (1-p)^(A.card * Aᶜ.card)) :
    μ.real (bad E) ≤ 2/((Fintype.card S:ℝ)-1) := by
  have th := mul_le_mul_of_nonneg_left (series hm (Fintype.card S/2)) (show (0:ℝ) ≤ 2 by norm_num)
  rw [mul_one_div,Finset.mul_sum] at th
  apply le_trans _ th
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun k hk => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  let m := Fintype.card S
  have ha : k+1 + (k+1) ≤ m := by unfold m; rw [mem_range] at hk; omega
  calc
    _ ≤ ∑ _A ∈ powersetCard (k+1) (univ : Finset S), (2:ℝ)*(1-p)^((k+1)*(m-(k+1))) := by
      refine sum_le_sum (fun A hA => (measureReal_union_le _ _).trans ?_)
      rw [law,law,compl_compl,Nat.mul_comm Aᶜ.card,card_compl,(mem_powersetCard.mp hA).2,two_mul]
    _ ≤ _ := by
      rw [sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (estimate hm ha hu hl) (by norm_num)
end RenewableSelfRevision.WitnessAudit.Graph
