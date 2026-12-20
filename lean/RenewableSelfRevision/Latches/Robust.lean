import RenewableSelfRevision.Latches.Match

noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
variable {S : Type*} [Fintype S] {p : Rates} {α β C t M : ℝ}

def paid (p : Rates) (_B : Fin 4 → ℝ → ℝ) (J : Fin 4 → ℝ → ℝ)
    (u : ℝ) (L : Fin 4 → ℝ) (t : ℝ) :=
  gradient (weights u (shortfall (start p) L)) (fun i => J i t)

def near (B : Fin 4 → ℝ → ℝ) (L : Fin 4 → ℝ) (t : ℝ) :=
  ∀ i, 0 ≤ B i t-L i ∧ B i t-L i ≤ t^2

theorem estimate (D : TwoDamage S p α β) (hu : Urgent p) (hW : 0 ≤ p.W) :
    ∃ E : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (u : ℝ) (L : Fin 4 → ℝ),
      u ∈ Icc (0:ℝ) 1 → near (baseline D) L t →
      |paid p (baseline D) (physicalRow D) u L t - t*(u/baseMass p*leadingGradient p α β)| ≤ E*t^2 ∧
      (let q := shortfall (start p) L
       0 < q 0 ∧ 0 < q 1 ∧ q 2 = 0 ∧ 0 < q 3) := by
  let R := 1 + ‖D.Q‖ + ‖D.R‖ + ∑ i, ‖D.v i‖
  have hr : 0 < R := by unfold R; positivity
  have hf : fits D R := by
    have hh := Finset.sum_nonneg (s:=Finset.univ) fun i => fun _ => norm_nonneg (D.v i)
    unfold R
    exact ⟨by linarith [norm_nonneg D.R],by linarith [norm_nonneg D.Q],fun i =>
      (Finset.single_le_sum (f:=fun i => ‖D.v i‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ i)).trans (by linarith [norm_nonneg D.Q,norm_nonneg D.R])⟩
  let K := ∑ i, |sensitivity p α β i|
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk' (i : Fin 4) : |sensitivity p α β i| ≤ K :=
    Finset.single_le_sum (f:=fun i => |sensitivity p α β i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  obtain ⟨C,hC,h⟩ := physical S hr
  have hp := mass_pos hu hW
  obtain ⟨h0,_,h1,h2,h3⟩ := urgent_coefficients hu hW
  have hn (i : Fin 4) : 0 < |decline p i| := by
    fin_cases i
    · exact abs_pos.mpr h0.ne'
    · exact abs_pos.mpr h1.ne'
    · exact abs_pos.mpr h2.ne
    · exact abs_pos.mpr h3.ne'
  have small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ t in 𝓝[>] (0:ℝ), a*t < b :=
    ((continuous_const.mul continuous_id).continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (show a*0 < b by simpa))
  refine ⟨err p C K,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,small (4*(C+1)) hp,
    eventually_all.mpr (fun i => small (C+1) (hn i))] with t hs ht hg hx
  intro u L hw hl
  have hb := fun i => (hs D hf i).1
  exact ⟨measured hw ht (shortfall_nonneg _ _) hp hC.le hk
    (fun i => (hs D hf i).2) hk' (short_bound ht hb hl) hg,
    active_set hu hW ht hb hl hx⟩

theorem strict_direction (D : TwoDamage S p α β) (hu : Urgent p) (hW : 0 ≤ p.W)
    {σ m : ℝ} (hm : 0 < m) (hs : 0 < σ * leadingGradient p α β)
    (hσ : |σ| = 1) :
    ∃ G > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ Icc m 1, ∀ L,
      near (baseline D) L t →
      G*t ≤ σ * paid p (baseline D) (physicalRow D) u L t := by
  obtain ⟨E,he⟩ := estimate D hu hW
  let G := m/baseMass p * (σ * leadingGradient p α β) / 2
  have hp := mass_pos hu hW
  have hg : 0 < G := by unfold G; positivity
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), E*t < G :=
    ((continuous_const.mul continuous_id).continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (show E*0 < G by simpa))
  refine ⟨G,hg,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,ht'] with t he' ht he''
  intro u hw L h
  have ht0 : 0 < t := ht
  have hn := (he' u L ⟨hm.le.trans hw.1,hw.2⟩ h).1
  have hh := mul_le_mul_of_nonneg_left hn (abs_nonneg σ)
  rw [←abs_mul,mul_sub,hσ,one_mul,abs_le] at hh
  have hl := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hw.1 hp.le) hs.le
  unfold G at he'' ⊢
  linarith [mul_le_mul_of_nonneg_right hl ht0.le, mul_lt_mul_of_pos_right he'' ht0]

end RenewableSelfRevision.Latches
