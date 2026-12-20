import RenewableSelfRevision.Supply.Seal

noncomputable section
namespace RenewableSelfRevision.Supply.Marks
open Finset Matrix Relation Sparse Set Ensemble Filter Topology
open scoped Classical
variable {S I A : Type*} [DecidableEq S] [Fintype S] [Fintype I] [Fintype A]
  {K J : Matrix S S ℝ} {ν : S → ℝ} {b u q z : ℝ} {x : I → Bool × S} {ξ : I → ℝ}
  (P : Marked I A)

def entry (ξ : I → ℝ) (x : I → Bool × S) (ν : S → ℝ) :=
  0 ≤ ξ ∧ (∀ i, 0 < ξ i → (x i).1 = true) ∧ (∀ f, ξ ⬝ᵥ (f ∘ x) = atFull ν ⬝ᵥ f)

theorem weighted (nn : NN K) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (hp : P.projects x 1 (slots K b u q))
    (hw : P.projects x z (slotPrice K J b u q z)) (he : entry ξ x ν)
    {c : ℝ} (hc : 0 ≤ c) {n m : ℕ} (hm : 1 ≤ c * z^m) :
    ξ ⬝ᵥ rare P n m ≤ c * survival (slotPrice K J b u q z) (atFull ν) n ∧
    q * survival (slots K b u q) (atFull ν) n - ξ ⬝ᵥ rare P n m ≤ ξ ⬝ᵥ enough P x n m ∧
    ξ ⬝ᵥ enough P x n m ≤ survival (slots K b u q) (atFull ν) n := by
  simp only [survival,←he.2.2]
  simp only [dotProduct,mul_sum,←sum_sub_distrib]
  refine ⟨sum_le_sum (fun i _ => ?_),sum_le_sum (fun i _ => ?_),sum_le_sum (fun i _ => ?_)⟩
  · rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (rare_le P hw ⟨hz.1,hz.2.le⟩ i hc hm) (he.1 i)
  · rcases (show 0 ≤ ξ i from he.1 i).eq_or_lt with hh|hh
    · simp [←hh]
    rw [mul_left_comm q,←mul_sub]
    apply mul_le_mul_of_nonneg_left _ hh.le
    refine le_trans (sub_le_sub_right ?_ _) (enough_ge P hp n m i)
    simp only [Function.comp_apply]
    have hi := he.2.1 i hh
    rw [show x i = (true,(x i).2) by rw [←hi]]
    exact slot_end nn hb.le (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self hq) n _
  exact mul_le_mul_of_nonneg_left (enough_le P hp n m i) (he.1 i)

theorem typed (nn : NN K) (hn : NN J) (hs : NN (K-J))
    (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1)
    (hν : 0 ≤ ν) (hv : b < peak K ν) (hm : ∀ i, ((K-J) *ᵥ 1) i < peak K ν)
    (hp : P.projects x 1 (slots K b u q)) (hw : P.projects x z (slotPrice K J b u q z))
    (he : entry ξ x ν) :
    ∃ (m : ℕ) (C r : ℝ), 0 < m ∧ 0 < C ∧ 0 < r ∧ r < one_factor b u (peak K ν) q ∧
      (∀ n, ξ ⬝ᵥ rare P n (n/m) ≤ C*r^n) ∧
      comparable (fun n => ξ ⬝ᵥ enough P x n (n/m))
        (comparisonTerm (exponent K ν) (one_factor b u (peak K ν) q)) := by
  let W := slotPrice K J b u q z
  let L := one_factor b u (peak K ν) q
  have hw' : NN W := slotPrice_nn nn hn hs hb.le (Set.Ioo_subset_Icc_self hu)
    (Set.Ioo_subset_Icc_self hq) hz.1.le
  obtain ⟨s,h1,h2⟩ := exists_between (slot_gap nn hn hs hb hu hq hz hv hm)
  have hs' := (peak_nn W (atFull ν)).trans_lt h1
  obtain ⟨c,m,hc,hc',hm',hc''⟩ := Marked.slack h2 (z:=z) ⟨hz.1,hz.2.le⟩
  obtain ⟨D,hD,hbound⟩ := peak_uniform hw' h1
  let C := (1+∑ i, atFull ν i)*D
  have hn' (i) : 0 ≤ atFull ν i := by
    unfold atFull
    split
    · exact hν _
    · exact le_rfl
  have hC : 0 < C := mul_pos
    (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hn' i)) hD
  have hcost (n : ℕ) : survival W (atFull ν) n ≤ C*s^n := by
    unfold C
    rw [mul_assoc,add_mul,one_mul,sum_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine sum_le_sum (s:=univ) fun i _ => ?_
    rcases (hn' i).eq_or_lt with hz'|hh
    · simp [←hz']
    exact mul_le_mul_of_nonneg_left (hbound n i ⟨_,hh,.refl⟩) hh.le
  have hcp := one_pos.trans hc
  have ht (n : ℕ) : ξ ⬝ᵥ rare P n (n/m) ≤ C*(c*s)^n := by
    have hu' := (weighted P nn hb hu hq hz hp hw he (n:=n) (pow_pos hcp _).le (hc'' n)).1
    rw [mul_pow,mul_left_comm C]
    exact hu'.trans (mul_le_mul_of_nonneg_left (hcost n) (pow_pos hcp _).le)
  refine ⟨m,C,c*s,hm',hC,mul_pos hcp hs',hc',ht,?_⟩
  have hret := served_power hb hu hq hv (powered_order nn hν (hb.trans hv)) (M:=1) one_pos
    (h:=1) le_rfl
  rw [one_factor_eq hb hu hq hv] at hret
  obtain ⟨a,A,ha,hA,hh⟩ := hret
  have hqa := mul_pos hq.1 ha
  refine ⟨q*a/2,A,half_pos hqa,hA,?_⟩
  filter_upwards [suppress (K:=C) (mul_pos hcp hs').le hc' (half_pos hqa)] with n hrare
  obtain ⟨hl,hu'⟩ := (weighted P nn hb hu hq hz hp hw he (n:=n) (pow_pos hcp _).le (hc'' n)).2
  rw [slot_full_mass] at hl hu'
  rw [comparisonTerm]
  refine ⟨le_trans ?_ hl,hu'.trans ((hh n).2.trans_eq (mul_assoc ..))⟩
  have hupper := (ht n).trans hrare.le
  have hL : 0 < L := (mul_pos hcp hs').trans hc'
  have hpoly : 1 ≤ (1+(n:ℝ))^exponent K ν := one_le_pow₀ (by simp)
  have hrare' := hupper.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (pow_pos hL _).le hpoly) (half_pos hqa).le)
  unfold L at hrare'
  linarith only [hrare',mul_le_mul_of_nonneg_left (hh n).1 hq.1.le]

end RenewableSelfRevision.Supply.Marks
