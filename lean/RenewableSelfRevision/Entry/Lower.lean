import RenewableSelfRevision.Entry.Realize

/-! Synthesis of the graph lower bound. Choose the chunk length first,
then fix it while the horizon goes to infinity along the required residue. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {S E X : Type*} [Fintype S] [Fintype E]

theorem large_chunk [Nonempty S] (G : Graph S E) {q H δ : ℝ} (hq : q < H) (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ 2*(Fintype.card S:ℝ) < n*δ ∧
      n*q + 2*(Fintype.card S:ℝ)*|q| <
        n*H - log (Fintype.card (Bucket S E n)) - 2*G.allowance := by
  let K := 2*(Fintype.card S:ℝ)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := (bucket_loss (S := S) (E := E)).add
    (ht.const_div_atTop (K*|q|+2*G.allowance))
  rw [zero_add] at h
  obtain ⟨n,h1,h2,h3⟩ := ((h.eventually_lt_const (sub_pos.mpr hq)).and
    (((ht.const_div_atTop K).eventually_lt_const hd).and (eventually_gt_atTop 0))).exists
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  rw [←add_div,div_lt_iff₀' hn] at h1
  refine ⟨n,h3,(div_lt_iff₀' hn).mp h2,?_⟩
  unfold K at h1
  linarith

namespace Ticket
variable [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Ticket S E X)
    {C : Set X} {M a : ℕ} {x : E → ℝ} {q ε : ℝ}

theorem lower_bound (hm : Divisible S M) (hx : T.allowed M a C x)
    (hq : q < T.graph.entropy x) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nat.ModEq M n a → exp (n*q) ≤ T.mass C ε n := by
  haveI : Nonempty S := ⟨T.start⟩
  let G := T.graph
  obtain ⟨h,⟨w,hw,ht,ha,hv⟩,hx'⟩ := hx
  let j := G.last T.start w
  have hw' : G.walk T.start j w := ⟨hw,rfl⟩
  let A := Family.single hw'
  obtain ⟨δ,hd,hδ⟩ := Simplex.lower_near h.simplex T.continuous (half_pos he)
  obtain ⟨n,hn,hs,hc⟩ := large_chunk G hq hd
  choose N h1 h2 h3 using Graph.attach h hw' hv hn
  let μ := fun b : G.Positive x n => G.share x b.val
  let c := fun b : G.Positive x n => log (G.raw x b.val) - 2*G.allowance
  let u := fun b : G.Positive x n => bucketCount b.val
  let D := ∑ b, μ b * N b
  let r := fun b => μ b / D
  have hu : ∑ b, μ b = 1 := G.positive_total x h n
  have hp (b : G.Positive x n) : 0 ≤ μ b := b.property.le
  have hl : (n:ℝ) ≤ D := by
    have hh := sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (h1 b)) (hp b))
    rwa [←sum_mul,hu,one_mul] at hh
  have hD : 0 < D := (Nat.cast_pos.mpr hn).trans_le hl
  have hu' : D ≤ n+2*(Fintype.card S:ℝ) := by
    have hh := sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (h2 b)) (hp b))
    rw [←sum_mul,hu,one_mul] at hh
    push_cast at hh
    exact hh
  have hmean (f : G.Positive x n → ℝ) :
      ∑ b, r b * f b = (∑ b, μ b * f b)/D := by
    rw [sum_div]
    exact sum_congr rfl fun b _ => div_mul_eq_mul_div _ _ _
  refine T.via_plan A ht ha hm.1 (filler h hm hw' hv) hx' he δ hδ r N u c
    (fun b => div_nonneg (hp b) hD.le) ?_ h3 ?_ ?_
  · rw [hmean (fun b => (N b:ℝ))]
    exact div_self hD.ne'
  · intro e
    rw [hmean (fun b => u b e),lt_div_iff₀ hD]
    have he' : (∑ b, μ b * u b e) = n*x e := G.positive_count x h n e
    rw [he']
    have hv' : x e ≤ 1 := h.simplex.box.2 e
    nlinarith [mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right hl hd.le]
  · rw [hmean c,lt_div_iff₀ hD]
    have hs' : ∑ b, μ b * c b =
        (∑ b : G.Positive x n, G.share x b.val * log (G.raw x b.val)) - 2*G.allowance := by
      simp only [c,mul_sub,sum_sub_distrib,←sum_mul,hu,one_mul,μ]
    rw [hs']
    have hq' := mul_le_mul (sub_le_iff_le_add'.mpr hu') (le_refl |q|) (abs_nonneg _)
      (by positivity)
    have hh := mul_le_mul_of_nonneg_left (le_abs_self q) (sub_nonneg.mpr hl)
    linarith [G.average_log x h n]

end Ticket
end RenewableSelfRevision.Entry
