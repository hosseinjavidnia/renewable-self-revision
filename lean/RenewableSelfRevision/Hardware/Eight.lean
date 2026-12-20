import RenewableSelfRevision.Hardware.Catalogue

open Real Set MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware.Compatibility

variable {V E Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : Compatibility V E) (M : Marks (Key V E) μ) {l u r : ℝ} {d : ℕ}

def Bands (M : Marks (Key V E) μ) (l u : ℝ) :=
  ∀ c : Reaction V E, μ.real (M.hit (.inl c)) ∈ Icc l u

theorem band (h : Bands M l u) (hl : 0 ≤ l) (i : E) :
    μ.real (G.motif M i) ∈ Icc (μ.real (G.profile M i)*l^8) (μ.real (G.profile M i)*u^8) := by
  have ha (k : Key V E) (hk : k ∈ G.channels i) : μ.real (M.hit k) ∈ Icc l u := by
    rcases k with k|k
    · exact h k
    simp [channels,vertex,edge] at hk
  rw [G.motif_mass, ← G.eight i, ←prod_const, ←prod_const]
  exact ⟨mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => hl) (fun k hk => (ha k hk).1))
    measureReal_nonneg, mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => measureReal_nonneg) (fun k hk => (ha k hk).2)) measureReal_nonneg⟩

variable [IsProbabilityMeasure μ] [Fintype E]

def present := ⋃ i : E, G.motif M i

theorem upper (h : Bands M l u) (hl : 0 ≤ l) :
    μ.real (G.present M) ≤ min 1 ((∑ i, μ.real (G.profile M i))*u^8) := by
  refine le_min measureReal_le_one ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [sum_mul]
  exact sum_le_sum fun i _ => (G.band M h hl i).2

omit [Fintype E] in
theorem covered (s : Finset E) (hs : G.matching s) :
    1-∏ i ∈ s, (1-μ.real (G.motif M i)) ≤ μ.real (G.present M) := by
  rw [← G.independent M s hs]
  refine measureReal_mono ?_
  exact iUnion₂_subset fun i _ => subset_iUnion _ i

omit [Fintype E] in
theorem coupon (s : Finset E) (hs : G.matching s) (h : Bands M l u) (hl : 0 ≤ l)
    (ht : ∀ i ∈ s, r ≤ μ.real (G.profile M i)) :
    1 - (1-r*l^8)^s.card ≤ μ.real (G.present M) := by
  refine le_trans (sub_le_sub_left ?_ _) (G.covered M s hs)
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => sub_nonneg.mpr measureReal_le_one)
    fun i hi => sub_le_sub_left ((mul_le_mul_of_nonneg_right (ht i hi) (by positivity)).trans
      (G.band M h hl i).1) _

theorem weighted_bounds (h : Bands M l u) (hl : 0 ≤ l)
    (hd : 0 < d) (hg : G.degree d) :
    let W := ∑ i, μ.real (G.profile M i)
    1-exp (-(W*l^8/((2*d-1:ℕ):ℝ))) ≤ μ.real (G.present M) ∧
    μ.real (G.present M) ≤ min 1 (W*u^8) := by
  intro W
  obtain ⟨s,hs,hq⟩ := G.weighted hd hg fun i => μ.real (G.profile M i)
  refine ⟨le_trans (sub_le_sub_left ?_ _) (G.covered M s hs),G.upper M h hl⟩
  have hu (i : E) : 1-μ.real (G.motif M i) ≤ exp (-(μ.real (G.profile M i)*l^8)) := by
    linarith [(G.band M h hl i).1,add_one_le_exp (-(μ.real (G.profile M i)*l^8))]
  refine (prod_le_prod (fun _ _ => sub_nonneg.mpr measureReal_le_one) (fun i _ => hu i)).trans ?_
  rw [← Real.exp_sum, exp_le_exp,sum_neg_distrib, neg_le_neg_iff, ←sum_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

theorem volume [Fintype V] (h : Bands M l u) (hl : 0 ≤ l) (hg : G.degree d) :
    μ.real (G.present M) ≤ (d:ℝ)/2*Fintype.card V*u^8 := by
  have hs : (∑ i, μ.real (G.profile M i)) ≤ Fintype.card E := by
    simpa using sum_le_sum (s := univ) (fun i _ => (show μ.real (G.profile M i) ≤ 1 from
      measureReal_le_one))
  have hi : (2:ℝ) * Fintype.card E ≤ Fintype.card V*d := by exact_mod_cast G.size hg
  exact (le_min_iff.mp (G.upper M h hl)).2.trans (mul_le_mul_of_nonneg_right (by linarith)
    (by positivity))

omit [Fintype E] in
theorem matched (s : Finset E) (hs : G.matching s) (h : Bands M l u) (hl : 0 ≤ l)
    (ht : ∀ i ∈ s, r ≤ μ.real (G.profile M i)) (hp : r*l^8 ∈ Icc (0:ℝ) 1)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ s.card) :
    1 - (1-r*l^8)^m ≤ μ.real (G.present M) := by
  apply le_trans _ (G.coupon M s hs h hl ht)
  rw [←Real.rpow_natCast (1-r*l^8) s.card] -- cast the matching cardinal
  exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge_of_imp
    (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1) hm' (by intros;linarith)) _

end RenewableSelfRevision.Hardware.Compatibility
