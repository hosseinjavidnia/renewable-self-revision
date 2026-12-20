import RenewableSelfRevision.Tenure.Receipts

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Topology Formation Formation.Prevalence Set
open scoped Classical
variable {S : Type*} (g : Greedy S) {q ξ D : ℝ}

def earning (ξ : ℝ) (i : S) (w : List Bool) := ξ^w.length * given g w true i

theorem earning_eq (ξ : ℝ) (i : S) (n : ℕ) (q : ℝ) :
    mix q (earning g ξ i) n = ξ^n*g.run q n true i := by
  have hh (f : List Bool → ℝ) (k : ℕ) :
      mix q (fun w => ξ^(w.length+k)*f w) n = ξ^(n+k)*mix q f n := by
    induction n generalizing k f with
    | zero => simp [mix]
    | succ n ih =>
      rw [mix,mix]
      simp only [List.length_cons,Nat.add_right_comm _ 1,add_assoc _ k 1]
      rw [ih,ih]
      ring
  simpa [earning,←averaged,average] using hh (fun w => given g w true i) 0

theorem bound_earning (hd : g.b ≤ D) (hp : ∀ i, g.P 1 i ≤ D)
    (he : 0 ≤ ξ) (i : S) (w : List Bool) :
    earning g ξ i w ∈ Icc (0:ℝ) (1*(ξ*D)^w.length) := by
  obtain ⟨hl,hu⟩ := bounded g hd hp w true
  rw [earning,one_mul,mul_pow]
  exact ⟨mul_nonneg (pow_nonneg he _) (hl i),
    mul_le_mul_of_nonneg_left (by simpa using hu i) (pow_nonneg he _)⟩

theorem ceiling (hd : g.b ≤ D) (hp : ∀ i, g.P 1 i ≤ D) (hD : D ≤ 1) (i : S)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    g.run q n true i ∈ Icc (0:ℝ) 1 := by
  rw [←averaged,average]
  apply mix_bound hq
  intro w _
  obtain ⟨hl,hu⟩ := bounded g hd hp w true
  refine ⟨hl i,?_⟩
  exact (hu i).trans (by simpa using pow_le_one₀ (g.hb.trans hd) hD (n:=w.length))

theorem active_growth (hd : g.b ≤ D) (hp : ∀ i, g.P 1 i ≤ D) (hD : D ≤ 1)
    (he : ξ ∈ Ico (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) (i : S) :
    DifferentiableAt ℝ (occupied g i ξ) q ∧
    gain g ξ ≤ deriv (occupied g i ξ) q := by
  have hz : ξ*D ∈ Ico (0:ℝ) 1 :=
    ⟨mul_nonneg he.1 (g.hb.trans hd),(mul_le_of_le_one_right he.1 hD).trans_lt he.2⟩
  have hh : (fun r => duration r (earning g ξ i)) = occupied g i ξ := by
    funext r
    simp [duration,earning_eq,occupied]
  have hs := (differentiable hz hq (bound_earning g hd hp he.1 i)).1.differentiableAt
  rw [hh] at hs
  refine ⟨hs,ge_of_tendsto hs.hasDerivAt.tendsto_slope_zero_right ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr hq.2)).filter_mono nhdsWithin_le_nhds] with s hs ht
  have hs' : 0 < s := hs
  have hr : q+s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith⟩
  have hu := g.tenure (Ioo_subset_Icc_self hq) hr (by linarith) he i (ceiling g hd hp hD i)
  rw [add_sub_cancel_left] at hu
  rw [smul_eq_mul,le_inv_mul_iff₀ hs']
  exact hu

end RenewableSelfRevision.Tenure
